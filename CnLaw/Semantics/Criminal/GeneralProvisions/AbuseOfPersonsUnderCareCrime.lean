import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百六十条之一：虐待被监护、看护人罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第四章：
第1款：对未成年人、老年人、患病的人、残疾人等负有监护、看护职责的人虐待被监护、看护的人，
情节恶劣的，处三年以下有期徒刑或者拘役。
第2款：单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，
依照前款的规定处罚。
第3款：有第一款行为，同时构成其他犯罪的，依照处罚较重的规定定罪处罚。

本模块按「第1款构成要件 → 第1款有期徒刑幅度 → 第2款单位犯罪 → 第3款从一重规则」核验第260条之一：
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月），拘役与罚金不在本模型；
第2款以“单位 ∧ 犯第1款之罪”为单位犯罪适用条件；第3款以“有第1款行为 ∧ 同时构成其他犯罪”为适用条件，
何者为“处罚较重的规定”由外部规范或事实核定。

本模块不认定立法缺陷。“未成年人、老年人、患病的人、残疾人等”“负有监护、看护职责”“虐待”
“情节恶劣”“单位”“直接负责的主管人员和其他直接责任人员”“同时构成其他犯罪”“处罚较重的规定”的认定、
与虐待罪（第260条）及其他犯罪的竞合、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalAbuseOfPersonsUnderCare

open CnLaw CnLaw.Organization

/-! ## 一、第260条之一第1款：虐待被监护、看护人罪的构成要件 -/

@[legal_model] structure AbuseOfPersonsUnderCareFacts where
  /-- 对未成年人、老年人、患病的人、残疾人等负有监护、看护职责的人。 -/
  hasCustodyOrCareDutyOverProtectedPerson : FactStatus
  /-- 虐待被监护、看护的人。 -/
  abusesPersonUnderCustodyOrCare : FactStatus
  /-- 情节恶劣。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art260_1Elements :
    LegalModel (AbuseOfPersonsUnderCareFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 260 1) "1"
       "对未成年人、老年人、患病的人、残疾人等负有监护、看护职责的人虐待被监护、看护的人，情节恶劣的，处三年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "对未成年人、老年人、患病的人、残疾人等负有监护、看护职责的人虐待被监护、看护的人，情节恶劣的，第260条之一第1款虐待被监护、看护人罪的构成要件成立；负有监护、看护职责、虐待被监护看护的人、情节恶劣三者任一不成立的不成立。"
     scopeNote := "只核第260条之一第1款的构成要件：对未成年人、老年人、患病的人、残疾人等负有监护、看护职责的人 ∧ 虐待被监护、看护的人 ∧ 情节恶劣；“未成年人、老年人、患病的人、残疾人等”的“等”为开放列举，本模型不将其收窄；“负有监护、看护职责”“虐待”“情节恶劣”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否对未成年人、老年人、患病的人、残疾人等负有监护、看护职责，是否虐待被监护、看护的人，是否情节恶劣。"] },
   fun f =>
     (f.hasCustodyOrCareDutyOverProtectedPerson.and
       f.abusesPersonUnderCustodyOrCare).and f.seriousCircumstances⟩

theorem art260_1_elements_iff (f : AbuseOfPersonsUnderCareFacts) :
    art260_1Elements.expected f = .established ↔
      f.hasCustodyOrCareDutyOverProtectedPerson = .established ∧
        f.abusesPersonUnderCustodyOrCare = .established ∧
        f.seriousCircumstances = .established := by
  unfold art260_1Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art260_1_elements_negated_iff (f : AbuseOfPersonsUnderCareFacts) :
    art260_1Elements.expected f = .negated ↔
      f.hasCustodyOrCareDutyOverProtectedPerson = .negated ∨
        f.abusesPersonUnderCustodyOrCare = .negated ∨
        f.seriousCircumstances = .negated := by
  unfold art260_1Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art260_1_elements_edges :
    art260_1Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art260_1Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art260_1Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art260_1Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art260_1Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art260_1Elements.expected ⟨.negated, .undetermined, .established⟩ = .negated := by
  decide

/-! ## 二、第260条之一第1款有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure AbuseOfPersonsUnderCareFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art260_1FixedTermBounds :
    LegalModel (AbuseOfPersonsUnderCareFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 260 1) "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第260条之一三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第260条之一“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第260条之一有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art260_1_fixed_term_bounds_iff (f : AbuseOfPersonsUnderCareFixedTermFacts) :
    art260_1FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art260_1FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art260_1_fixed_term_bounds_negated_iff (f : AbuseOfPersonsUnderCareFixedTermFacts) :
    art260_1FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art260_1FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art260_1_fixed_term_bounds_edges :
    art260_1FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art260_1FixedTermBounds.expected ⟨6⟩ = .established ∧
    art260_1FixedTermBounds.expected ⟨36⟩ = .established ∧
    art260_1FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

/-! ## 三、第260条之一第2款：单位犯罪 -/

@[legal_model] structure AbuseOfPersonsUnderCareUnitFacts where
  /-- 单位。 -/
  isUnit : FactStatus
  /-- 犯第260条之一第1款之罪。 -/
  commitsParagraphOneCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art260_1UnitCrime :
    LegalModel (AbuseOfPersonsUnderCareUnitFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 260 1) "2"
       "单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。"
     methods := [.literal]
     conclusion := "单位犯第260条之一第1款之罪的，第260条之一第2款成立：对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第1款的规定处罚。"
     scopeNote := "只核第260条之一第2款的适用条件：单位 ∧ 犯第1款之罪；“单位”“直接负责的主管人员和其他直接责任人员”的认定与罚金数额由外部规范或事实核定。"
     externalFacts := ["是否为单位，是否犯第260条之一第1款之罪。"] },
   fun f => f.isUnit.and f.commitsParagraphOneCrime⟩

theorem art260_1_unit_crime_iff (f : AbuseOfPersonsUnderCareUnitFacts) :
    art260_1UnitCrime.expected f = .established ↔
      f.isUnit = .established ∧ f.commitsParagraphOneCrime = .established := by
  unfold art260_1UnitCrime
  simp only [FactStatus.and_eq_established_iff]

theorem art260_1_unit_crime_negated_iff (f : AbuseOfPersonsUnderCareUnitFacts) :
    art260_1UnitCrime.expected f = .negated ↔
      f.isUnit = .negated ∨ f.commitsParagraphOneCrime = .negated := by
  unfold art260_1UnitCrime
  simp only [FactStatus.and_eq_negated_iff]

theorem art260_1_unit_crime_edges :
    art260_1UnitCrime.expected ⟨.established, .established⟩ = .established ∧
    art260_1UnitCrime.expected ⟨.negated, .established⟩ = .negated ∧
    art260_1UnitCrime.expected ⟨.established, .negated⟩ = .negated ∧
    art260_1UnitCrime.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 四、第260条之一第3款：从一重规则的适用条件 -/

@[legal_model] structure AbuseOfPersonsUnderCareConcurrenceFacts where
  /-- 有第1款行为。 -/
  commitsParagraphOneAct : FactStatus
  /-- 同时构成其他犯罪。 -/
  simultaneouslyConstitutesOtherCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art260_1HeavierProvisionRule :
    LegalModel (AbuseOfPersonsUnderCareConcurrenceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 260 1) "3"
       "有第一款行为，同时构成其他犯罪的，依照处罚较重的规定定罪处罚。"
     methods := [.literal]
     conclusion := "有第260条之一第1款行为，同时构成其他犯罪的，第260条之一第3款的从一重规则成立：依照处罚较重的规定定罪处罚；二者之一不成立的不成立。"
     scopeNote := "只核第260条之一第3款从一重规则的适用条件：有第1款行为 ∧ 同时构成其他犯罪；何者为“处罚较重的规定”由外部规范或事实核定。"
     externalFacts := ["是否有第260条之一第1款行为，是否同时构成其他犯罪。"] },
   fun f => f.commitsParagraphOneAct.and f.simultaneouslyConstitutesOtherCrime⟩

theorem art260_1_heavier_provision_rule_iff (f : AbuseOfPersonsUnderCareConcurrenceFacts) :
    art260_1HeavierProvisionRule.expected f = .established ↔
      f.commitsParagraphOneAct = .established ∧
        f.simultaneouslyConstitutesOtherCrime = .established := by
  unfold art260_1HeavierProvisionRule
  simp only [FactStatus.and_eq_established_iff]

theorem art260_1_heavier_provision_rule_negated_iff (f : AbuseOfPersonsUnderCareConcurrenceFacts) :
    art260_1HeavierProvisionRule.expected f = .negated ↔
      f.commitsParagraphOneAct = .negated ∨
        f.simultaneouslyConstitutesOtherCrime = .negated := by
  unfold art260_1HeavierProvisionRule
  simp only [FactStatus.and_eq_negated_iff]

theorem art260_1_heavier_provision_rule_edges :
    art260_1HeavierProvisionRule.expected ⟨.established, .established⟩ = .established ∧
    art260_1HeavierProvisionRule.expected ⟨.negated, .established⟩ = .negated ∧
    art260_1HeavierProvisionRule.expected ⟨.established, .negated⟩ = .negated ∧
    art260_1HeavierProvisionRule.expected ⟨.established, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art260_1Elements.reading.source.provision.article,
        art260_1Elements.reading.source.provision.paragraph),
      (art260_1FixedTermBounds.reading.source.provision.article,
        art260_1FixedTermBounds.reading.source.provision.paragraph),
      (art260_1UnitCrime.reading.source.provision.article,
        art260_1UnitCrime.reading.source.provision.paragraph),
      (art260_1HeavierProvisionRule.reading.source.provision.article,
        art260_1HeavierProvisionRule.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [((.inserted 260 1 : ArticleId), "1"), ((.inserted 260 1 : ArticleId), "1"),
       ((.inserted 260 1 : ArticleId), "2"), ((.inserted 260 1 : ArticleId), "3")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art260_1FixedTermBounds.supporting.map (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalAbuseOfPersonsUnderCare
