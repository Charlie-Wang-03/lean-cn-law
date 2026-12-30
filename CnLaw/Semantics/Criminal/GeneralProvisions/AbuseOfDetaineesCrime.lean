import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百四十八条：虐待被监管人罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第四章：
监狱、拘留所、看守所等监管机构的监管人员对被监管人进行殴打或者体罚虐待，情节严重的，
处三年以下有期徒刑或者拘役；情节特别严重的，处三年以上十年以下有期徒刑。
致人伤残、死亡的，依照本法第二百三十四条、第二百三十二条的规定定罪从重处罚。
监管人员指使被监管人殴打或者体罚虐待其他被监管人的，依照前款的规定处罚。

本模块按「构成要件 → 两档法定刑 → 有期徒刑幅度 → 指使被监管人」核验第248条：
构成要件为“监管人员 ∧ 对被监管人进行殴打或者体罚虐待 ∧ 情节严重”；
两档法定刑为三年以下（基本档）与三年以上十年以下（情节特别严重的加重档），互斥；
有期徒刑月数依第45条与第99条核定（6–36 / 36–120）；
第二款“监管人员指使被监管人殴打或者体罚虐待其他被监管人的，依照前款的规定处罚”。
“致人伤残、死亡的，依照第234条、第232条定罪从重处罚”的转化条款不在本模型。

本模块不认定立法缺陷。“监管机构的监管人员”“被监管人”“殴打或者体罚虐待”“情节严重”
“情节特别严重”“指使”的认定、转化条款的适用、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalAbuseOfDetainees

open CnLaw CnLaw.Organization

/-! ## 一、第248条第1款：虐待被监管人罪的构成要件 -/

@[legal_model] structure AbuseOfDetaineesElementFacts where
  /-- 监狱、拘留所、看守所等监管机构的监管人员。 -/
  isSupervisoryPersonnel : FactStatus
  /-- 对被监管人进行殴打或者体罚虐待。 -/
  abusesOrCorporalPunishesDetainee : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art248AbuseOfDetaineesElements :
    LegalModel (AbuseOfDetaineesElementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 248 "1"
       "监狱、拘留所、看守所等监管机构的监管人员对被监管人进行殴打或者体罚虐待，情节严重的，处三年以下有期徒刑或者拘役；情节特别严重的，处三年以上十年以下有期徒刑。"
     methods := [.literal]
     conclusion := "监狱、拘留所、看守所等监管机构的监管人员对被监管人进行殴打或者体罚虐待，且情节严重的，第248条虐待被监管人罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第248条第1款的构成要件：监管人员、对被监管人进行殴打或者体罚虐待、情节严重三者并存时成立；“监管机构的监管人员”“被监管人”“殴打或者体罚虐待”“情节严重”的认定由外部事实或有权解释核定；转化条款（致人伤残、死亡依第234、232条定罪从重）不在本模型。"
     externalFacts := ["是否为监狱、拘留所、看守所等监管机构的监管人员，是否对被监管人进行殴打或者体罚虐待，是否情节严重。"] },
   fun f => (f.isSupervisoryPersonnel.and f.abusesOrCorporalPunishesDetainee).and f.seriousCircumstances⟩

theorem art248_abuse_of_detainees_elements_iff (f : AbuseOfDetaineesElementFacts) :
    art248AbuseOfDetaineesElements.expected f = .established ↔
      f.isSupervisoryPersonnel = .established ∧
        f.abusesOrCorporalPunishesDetainee = .established ∧
          f.seriousCircumstances = .established := by
  unfold art248AbuseOfDetaineesElements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art248_abuse_of_detainees_elements_negated_iff (f : AbuseOfDetaineesElementFacts) :
    art248AbuseOfDetaineesElements.expected f = .negated ↔
      f.isSupervisoryPersonnel = .negated ∨
        f.abusesOrCorporalPunishesDetainee = .negated ∨
          f.seriousCircumstances = .negated := by
  unfold art248AbuseOfDetaineesElements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art248_abuse_of_detainees_elements_edges :
    art248AbuseOfDetaineesElements.expected ⟨.established, .established, .established⟩ = .established ∧
    art248AbuseOfDetaineesElements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art248AbuseOfDetaineesElements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art248AbuseOfDetaineesElements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art248AbuseOfDetaineesElements.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第248条第1款：两档法定刑 -/

@[legal_model] structure AbuseOfDetaineesPenaltyFacts where
  /-- 第248条第1款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节特别严重。 -/
  especiallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第248条第1款两档法定刑分量：第一分量为“三年以下有期徒刑或者拘役”基本档，
第二分量为“三年以上十年以下有期徒刑”加重档。 -/
@[legal_model] def art248PenaltyTiers :
    LegalModel (AbuseOfDetaineesPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 248 "1"
       "处三年以下有期徒刑或者拘役；情节特别严重的，处三年以上十年以下有期徒刑。"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节非特别严重的，处三年以下有期徒刑或者拘役；构成要件成立且情节特别严重的，处三年以上十年以下有期徒刑。"
     scopeNote := "只核第248条第1款的两档法定刑选择；“情节特别严重”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["虐待被监管人罪的构成要件是否成立，是否情节特别严重。"] },
   fun f =>
     (f.elementsEstablished.and f.especiallySeriousCircumstances.not,
      f.elementsEstablished.and f.especiallySeriousCircumstances)⟩

theorem art248_penalty_tiers_iff (f : AbuseOfDetaineesPenaltyFacts) :
    ((art248PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .negated) ∧
    ((art248PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .established) := by
  unfold art248PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art248_penalty_tiers_negated_iff (f : AbuseOfDetaineesPenaltyFacts) :
    ((art248PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .established) ∧
    ((art248PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .negated) := by
  unfold art248PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art248_penalty_tiers_exclusive (f : AbuseOfDetaineesPenaltyFacts) :
    ¬ ((art248PenaltyTiers.expected f).1 = .established ∧
        (art248PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art248_penalty_tiers_edges :
    (art248PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art248PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art248PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art248PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art248PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art248PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art248PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art248PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第248条有期徒刑幅度：三年以下 6–36 月、三年以上十年以下 36–120 月（第45条、第99条） -/

@[legal_model] structure AbuseOfDetaineesFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art248BasicFixedTermBounds :
    LegalModel (AbuseOfDetaineesFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 248 "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第248条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第248条基本档有期徒刑的闭区间与第45条总则幅度；拘役等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art248_basic_fixed_term_bounds_iff (f : AbuseOfDetaineesFixedTermFacts) :
    art248BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art248BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art248_basic_fixed_term_bounds_negated_iff (f : AbuseOfDetaineesFixedTermFacts) :
    art248BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art248BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art248_basic_fixed_term_bounds_edges :
    art248BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art248BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art248BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art248BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art248AggravatedFixedTermBounds :
    LegalModel (AbuseOfDetaineesFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 248 "1"
       "情节特别严重的，处三年以上十年以下有期徒刑"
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
     conclusion := "第248条加重档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）。"
     scopeNote := "只核第248条加重档有期徒刑的闭区间与第45条总则幅度；其他总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art248_aggravated_fixed_term_bounds_iff (f : AbuseOfDetaineesFixedTermFacts) :
    art248AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art248AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art248_aggravated_fixed_term_bounds_negated_iff (f : AbuseOfDetaineesFixedTermFacts) :
    art248AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art248AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art248_aggravated_fixed_term_bounds_edges :
    art248AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art248AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art248AggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art248AggravatedFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

/-! ## 四、第248条第2款：监管人员指使被监管人殴打或者体罚虐待其他被监管人 -/

@[legal_model] structure DirectingDetaineeAbuseFacts where
  /-- 监管人员。 -/
  isSupervisoryPersonnel : FactStatus
  /-- 指使被监管人殴打或者体罚虐待其他被监管人。 -/
  directsDetaineeAbuse : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art248DirectingDetaineeAbuse :
    LegalModel (DirectingDetaineeAbuseFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 248 "2"
       "监管人员指使被监管人殴打或者体罚虐待其他被监管人的，依照前款的规定处罚。"
     methods := [.literal]
     conclusion := "监管人员指使被监管人殴打或者体罚虐待其他被监管人的，第248条第2款成立，依照前款的规定处罚。"
     scopeNote := "只核第248条第2款：监管人员 ∧ 指使被监管人殴打或者体罚虐待其他被监管人；依前款处罚，故沿用第1款的构成要件与两档法定刑（情节严重与情节特别严重的认定由外部核定）。"
     externalFacts := ["是否为监管人员，是否指使被监管人殴打或者体罚虐待其他被监管人。"] },
   fun f => f.isSupervisoryPersonnel.and f.directsDetaineeAbuse⟩

theorem art248_directing_detainee_abuse_iff (f : DirectingDetaineeAbuseFacts) :
    art248DirectingDetaineeAbuse.expected f = .established ↔
      f.isSupervisoryPersonnel = .established ∧ f.directsDetaineeAbuse = .established := by
  unfold art248DirectingDetaineeAbuse
  simp only [FactStatus.and_eq_established_iff]

theorem art248_directing_detainee_abuse_negated_iff (f : DirectingDetaineeAbuseFacts) :
    art248DirectingDetaineeAbuse.expected f = .negated ↔
      f.isSupervisoryPersonnel = .negated ∨ f.directsDetaineeAbuse = .negated := by
  unfold art248DirectingDetaineeAbuse
  simp only [FactStatus.and_eq_negated_iff]

theorem art248_directing_detainee_abuse_edges :
    art248DirectingDetaineeAbuse.expected ⟨.established, .established⟩ = .established ∧
    art248DirectingDetaineeAbuse.expected ⟨.established, .negated⟩ = .negated ∧
    art248DirectingDetaineeAbuse.expected ⟨.negated, .established⟩ = .negated ∧
    art248DirectingDetaineeAbuse.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art248AbuseOfDetaineesElements.reading.source.provision.article.base,
        art248AbuseOfDetaineesElements.reading.source.provision.paragraph),
      (art248PenaltyTiers.reading.source.provision.article.base,
        art248PenaltyTiers.reading.source.provision.paragraph),
      (art248BasicFixedTermBounds.reading.source.provision.article.base,
        art248BasicFixedTermBounds.reading.source.provision.paragraph),
      (art248AggravatedFixedTermBounds.reading.source.provision.article.base,
        art248AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art248DirectingDetaineeAbuse.reading.source.provision.article.base,
        art248DirectingDetaineeAbuse.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(248, "1"), (248, "1"), (248, "1"), (248, "1"), (248, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art248BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art248AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalAbuseOfDetainees
