import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百二十六条：违规制造、销售枪支罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第二章：
依法被指定、确定的枪支制造企业、销售企业，违反枪支管理规定，有下列行为之一的，
对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处五年以下有期徒刑；
情节严重的，处五年以上十年以下有期徒刑；情节特别严重的，处十年以上有期徒刑或者无期徒刑：
（一）以非法销售为目的，超过限额或者不按照规定的品种制造、配售枪支的；
（二）以非法销售为目的，制造无号、重号、假号的枪支的；
（三）非法销售枪支或者在境内销售为出口制造的枪支的。

本模块按「构成要件 → 三档法定刑 → 有期徒刑幅度」核验第126条：
构成要件为“依法被指定、确定的枪支制造企业、销售企业 ∧ 违反枪支管理规定 ∧ 三种行为之一”；
三档法定刑为五年以下、五年以上十年以下、十年以上有期徒刑或者无期徒刑，三者互斥；
有期徒刑月数依第45条与第99条核定（基本档 6–60 个月、严重档 60–120 个月、特别严重档 120–180 个月）。

本模块不认定立法缺陷。“依法被指定、确定的枪支制造企业、销售企业”的范围、三项行为的认定、
“情节严重”“情节特别严重”的标准、单位罚金的数额、与非法买卖枪支罪（第125条）等罪的竞合、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalUnlawfulGunManufactureSale

open CnLaw CnLaw.Organization

/-! ## 一、第126条：违规制造、销售枪支罪的构成要件 -/

@[legal_model] structure GunEnterpriseOffenceFacts where
  /-- 依法被指定、确定的枪支制造企业、销售企业。 -/
  designatedGunEnterprise : FactStatus
  /-- 违反枪支管理规定。 -/
  violatesGunRegulations : FactStatus
  /-- 行为一：以非法销售为目的，超过限额或者不按照规定的品种制造、配售枪支。 -/
  actOverQuotaOrNonConforming : FactStatus
  /-- 行为二：以非法销售为目的，制造无号、重号、假号的枪支。 -/
  actUnnumberedOrDuplicateNumber : FactStatus
  /-- 行为三：非法销售枪支，或者在境内销售为出口制造的枪支。 -/
  actIllegalSaleOrExportDomesticSale : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art126GunEnterpriseOffenceElements :
    LegalModel (GunEnterpriseOffenceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 126 "1"
       "依法被指定、确定的枪支制造企业、销售企业，违反枪支管理规定，有下列行为之一的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处五年以下有期徒刑；情节严重的，处五年以上十年以下有期徒刑；情节特别严重的，处十年以上有期徒刑或者无期徒刑"
     methods := [.literal]
     conclusion := "依法被指定、确定的枪支制造企业、销售企业，违反枪支管理规定，有第126条所列三项行为之一的，第126条违规制造、销售枪支罪的构成要件成立；主体、违反规定或三项行为之一不成立的不成立。"
     scopeNote := "只核第126条的构成要件：依法被指定、确定的枪支制造企业、销售企业、违反枪支管理规定、三项行为之一三者并存时成立；三项行为的外延、主体资格与“违反枪支管理规定”的认定由外部事实或有权解释核定；对单位判处罚金及对直接责任人员处罚的分离不在本模型。"
     externalFacts := ["是否为依法被指定、确定的枪支制造企业、销售企业，是否违反枪支管理规定，是否实施第126条所列三项行为之一。"] },
   fun f =>
     (f.designatedGunEnterprise.and f.violatesGunRegulations).and
       ((f.actOverQuotaOrNonConforming.or f.actUnnumberedOrDuplicateNumber).or
         f.actIllegalSaleOrExportDomesticSale)⟩

theorem art126_gun_enterprise_offence_elements_iff (f : GunEnterpriseOffenceFacts) :
    art126GunEnterpriseOffenceElements.expected f = .established ↔
      f.designatedGunEnterprise = .established ∧
        f.violatesGunRegulations = .established ∧
          (f.actOverQuotaOrNonConforming = .established ∨
            f.actUnnumberedOrDuplicateNumber = .established ∨
              f.actIllegalSaleOrExportDomesticSale = .established) := by
  unfold art126GunEnterpriseOffenceElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art126_gun_enterprise_offence_elements_negated_iff (f : GunEnterpriseOffenceFacts) :
    art126GunEnterpriseOffenceElements.expected f = .negated ↔
      f.designatedGunEnterprise = .negated ∨
        f.violatesGunRegulations = .negated ∨
          (f.actOverQuotaOrNonConforming = .negated ∧
            f.actUnnumberedOrDuplicateNumber = .negated ∧
              f.actIllegalSaleOrExportDomesticSale = .negated) := by
  unfold art126GunEnterpriseOffenceElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art126_gun_enterprise_offence_elements_edges :
    art126GunEnterpriseOffenceElements.expected
        ⟨.established, .established, .established, .negated, .negated⟩ = .established ∧
    art126GunEnterpriseOffenceElements.expected
        ⟨.established, .established, .negated, .established, .negated⟩ = .established ∧
    art126GunEnterpriseOffenceElements.expected
        ⟨.established, .established, .negated, .negated, .established⟩ = .established ∧
    art126GunEnterpriseOffenceElements.expected
        ⟨.established, .established, .negated, .negated, .negated⟩ = .negated ∧
    art126GunEnterpriseOffenceElements.expected
        ⟨.established, .established, .undetermined, .negated, .negated⟩ = .undetermined ∧
    art126GunEnterpriseOffenceElements.expected
        ⟨.negated, .established, .established, .negated, .negated⟩ = .negated := by
  decide

/-! ## 二、第126条：三档法定刑的选择 -/

@[legal_model] structure GunEnterprisePenaltyFacts where
  /-- 第126条构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  /-- 情节特别严重。 -/
  especiallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第126条三档法定刑分量：第一分量为“五年以下有期徒刑”基本档，
第二分量为“五年以上十年以下有期徒刑”严重档，
第三分量为“十年以上有期徒刑或者无期徒刑”特别严重档。 -/
@[legal_model] def art126PenaltyTiers :
    LegalModel (GunEnterprisePenaltyFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 126 "1"
       "对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处五年以下有期徒刑；情节严重的，处五年以上十年以下有期徒刑；情节特别严重的，处十年以上有期徒刑或者无期徒刑"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节严重、情节特别严重均不成立的，处五年以下有期徒刑；构成要件成立且情节严重的，处五年以上十年以下有期徒刑；构成要件成立且情节特别严重的，处十年以上有期徒刑或者无期徒刑。"
     scopeNote := "只核第126条文字规定的三档法定刑选择；“情节严重”“情节特别严重”的认定由外部核定，不假定“情节特别严重”必然以“情节严重”成立为前提（两者作为独立三值输入）；对单位的罚金不在本模型。"
     assumptions := ["“情节严重”与“情节特别严重”作为独立三值输入，不设为蕴含关系；特别严重成立时直接进入第三档。"]
     externalFacts := ["违规制造、销售枪支罪的构成要件是否成立，是否情节严重，是否情节特别严重。"] },
   fun f =>
     (f.elementsEstablished.and (f.seriousCircumstances.not.and f.especiallySeriousCircumstances.not),
      (f.elementsEstablished.and f.seriousCircumstances).and f.especiallySeriousCircumstances.not,
      f.elementsEstablished.and f.especiallySeriousCircumstances)⟩

theorem art126_penalty_tiers_iff (f : GunEnterprisePenaltyFacts) :
    ((art126PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .negated ∧
        f.especiallySeriousCircumstances = .negated) ∧
    ((art126PenaltyTiers.expected f).2.1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established ∧
        f.especiallySeriousCircumstances = .negated) ∧
    ((art126PenaltyTiers.expected f).2.2 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .established) := by
  unfold art126PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art126_penalty_tiers_negated_iff (f : GunEnterprisePenaltyFacts) :
    ((art126PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established ∨
        f.especiallySeriousCircumstances = .established) ∧
    ((art126PenaltyTiers.expected f).2.1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated ∨
        f.especiallySeriousCircumstances = .established) ∧
    ((art126PenaltyTiers.expected f).2.2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .negated) := by
  unfold art126PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art126_penalty_tiers_exclusive (f : GunEnterprisePenaltyFacts) :
    (¬ ((art126PenaltyTiers.expected f).1 = .established ∧
        (art126PenaltyTiers.expected f).2.1 = .established)) ∧
    (¬ ((art126PenaltyTiers.expected f).1 = .established ∧
        (art126PenaltyTiers.expected f).2.2 = .established)) ∧
    (¬ ((art126PenaltyTiers.expected f).2.1 = .established ∧
        (art126PenaltyTiers.expected f).2.2 = .established)) := by
  cases f with
  | mk e s es => cases e <;> cases s <;> cases es <;> decide

theorem art126_penalty_tiers_edges :
    (art126PenaltyTiers.expected ⟨.established, .negated, .negated⟩).1 = .established ∧
    (art126PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2.1 = .negated ∧
    (art126PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2.2 = .negated ∧
    (art126PenaltyTiers.expected ⟨.established, .established, .negated⟩).1 = .negated ∧
    (art126PenaltyTiers.expected ⟨.established, .established, .negated⟩).2.1 = .established ∧
    (art126PenaltyTiers.expected ⟨.established, .established, .negated⟩).2.2 = .negated ∧
    (art126PenaltyTiers.expected ⟨.established, .negated, .established⟩).1 = .negated ∧
    (art126PenaltyTiers.expected ⟨.established, .negated, .established⟩).2.1 = .negated ∧
    (art126PenaltyTiers.expected ⟨.established, .negated, .established⟩).2.2 = .established ∧
    (art126PenaltyTiers.expected ⟨.negated, .established, .established⟩).1 = .negated ∧
    (art126PenaltyTiers.expected ⟨.negated, .established, .established⟩).2.1 = .negated ∧
    (art126PenaltyTiers.expected ⟨.negated, .established, .established⟩).2.2 = .negated ∧
    (art126PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).1 = .undetermined ∧
    (art126PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).2.1 = .undetermined ∧
    (art126PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).2.2 = .negated := by
  decide

/-! ## 三、第126条有期徒刑幅度：五年以下 / 五年以上十年以下 / 十年以上（第45条、第99条） -/

@[legal_model] structure GunEnterpriseFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art126BasicFixedTermBounds :
    LegalModel (GunEnterpriseFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 126 "1"
       "处五年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，基本档五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第126条基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）。"
     scopeNote := "只核第126条基本档有期徒刑的闭区间与第45条总则幅度。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art126_basic_fixed_term_bounds_iff (f : GunEnterpriseFixedTermFacts) :
    art126BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art126BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art126_basic_fixed_term_bounds_negated_iff (f : GunEnterpriseFixedTermFacts) :
    art126BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art126BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art126_basic_fixed_term_bounds_edges :
    art126BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art126BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art126BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art126BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art126SeriousFixedTermBounds :
    LegalModel (GunEnterpriseFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 126 "1"
       "情节严重的，处五年以上十年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故五年以上十年以下为闭区间 60 至 120 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第126条严重档“五年以上十年以下有期徒刑”的宣告刑月数须在 60 至 120 个月之间（含本数）。"
     scopeNote := "只核第126条严重档有期徒刑的闭区间与第45条总则幅度。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art126_serious_fixed_term_bounds_iff (f : GunEnterpriseFixedTermFacts) :
    art126SeriousFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art126SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art126_serious_fixed_term_bounds_negated_iff (f : GunEnterpriseFixedTermFacts) :
    art126SeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 120 < f.sentencedMonths := by
  unfold art126SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art126_serious_fixed_term_bounds_edges :
    art126SeriousFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art126SeriousFixedTermBounds.expected ⟨60⟩ = .established ∧
    art126SeriousFixedTermBounds.expected ⟨120⟩ = .established ∧
    art126SeriousFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art126EspeciallySeriousFixedTermBounds :
    LegalModel (GunEnterpriseFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 126 "1"
       "情节特别严重的，处十年以上有期徒刑或者无期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，特别严重档“十年以上”的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故十年以上以120个月为下限并包括120个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第126条特别严重档“十年以上有期徒刑”的宣告刑月数须在 120 至 180 个月之间（第45条十五年上限、第99条“以上”包括本数；无期徒刑不在本模型）。"
     scopeNote := "只核第126条特别严重档有期徒刑的下限与第45条上限；无期徒刑、减轻处罚、数罪并罚及其他总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art126_especially_serious_fixed_term_bounds_iff (f : GunEnterpriseFixedTermFacts) :
    art126EspeciallySeriousFixedTermBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art126EspeciallySeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art126_especially_serious_fixed_term_bounds_negated_iff (f : GunEnterpriseFixedTermFacts) :
    art126EspeciallySeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 180 < f.sentencedMonths := by
  unfold art126EspeciallySeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art126_especially_serious_fixed_term_bounds_edges :
    art126EspeciallySeriousFixedTermBounds.expected ⟨119⟩ = .negated ∧
    art126EspeciallySeriousFixedTermBounds.expected ⟨120⟩ = .established ∧
    art126EspeciallySeriousFixedTermBounds.expected ⟨180⟩ = .established ∧
    art126EspeciallySeriousFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art126GunEnterpriseOffenceElements.reading.source.provision.article.base,
        art126GunEnterpriseOffenceElements.reading.source.provision.paragraph),
      (art126PenaltyTiers.reading.source.provision.article.base,
        art126PenaltyTiers.reading.source.provision.paragraph),
      (art126BasicFixedTermBounds.reading.source.provision.article.base,
        art126BasicFixedTermBounds.reading.source.provision.paragraph),
      (art126SeriousFixedTermBounds.reading.source.provision.article.base,
        art126SeriousFixedTermBounds.reading.source.provision.paragraph),
      (art126EspeciallySeriousFixedTermBounds.reading.source.provision.article.base,
        art126EspeciallySeriousFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(126, "1"), (126, "1"), (126, "1"), (126, "1"), (126, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art126BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art126SeriousFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art126EspeciallySeriousFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalUnlawfulGunManufactureSale
