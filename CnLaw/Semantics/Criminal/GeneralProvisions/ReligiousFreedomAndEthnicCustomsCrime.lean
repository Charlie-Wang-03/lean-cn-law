import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百五十一条：非法剥夺公民宗教信仰自由罪；侵犯少数民族风俗习惯罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第四章：
国家机关工作人员非法剥夺公民的宗教信仰自由和侵犯少数民族风俗习惯，情节严重的，
处二年以下有期徒刑或者拘役。

本模块按「构成要件 → 有期徒刑幅度」核验第251条：
构成要件为“国家机关工作人员 ∧（非法剥夺公民的宗教信仰自由 ∨ 侵犯少数民族风俗习惯） ∧ 情节严重”；
两项行为对应选择性罪名（非法剥夺公民宗教信仰自由罪、侵犯少数民族风俗习惯罪）而择一成立；
有期徒刑幅度依第45条与第99条核定（二年以下 = 6 至 24 个月），拘役不在本模型。

本模块不认定立法缺陷。“国家机关工作人员”“非法剥夺公民的宗教信仰自由”“侵犯少数民族风俗习惯”
“情节严重”的认定、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalReligiousFreedomAndEthnicCustoms

open CnLaw CnLaw.Organization

/-! ## 一、第251条：两项选择性罪名的构成要件 -/

@[legal_model] structure ReligiousFreedomAndEthnicCustomsFacts where
  /-- 国家机关工作人员。 -/
  isStateOrganPersonnel : FactStatus
  /-- 非法剥夺公民的宗教信仰自由。 -/
  illegallyDeprivesReligiousFreedom : FactStatus
  /-- 侵犯少数民族风俗习惯。 -/
  infringesMinorityCustoms : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art251ReligiousFreedomAndEthnicCustomsElements :
    LegalModel (ReligiousFreedomAndEthnicCustomsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 251 "1"
       "国家机关工作人员非法剥夺公民的宗教信仰自由和侵犯少数民族风俗习惯，情节严重的，处二年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "国家机关工作人员非法剥夺公民的宗教信仰自由，或者侵犯少数民族风俗习惯，情节严重的，第251条两项选择性罪名的构成要件成立；主体、行为、情节要件有一不成立的不成立。"
     scopeNote := "只核第251条的构成要件：国家机关工作人员 ∧（非法剥夺公民的宗教信仰自由 ∨ 侵犯少数民族风俗习惯） ∧ 情节严重；“国家机关工作人员”“非法剥夺公民的宗教信仰自由”“侵犯少数民族风俗习惯”“情节严重”的认定由外部事实或有权解释核定；两项行为分别对应选择性罪名，择一成立。"
     externalFacts := ["是否为国家机关工作人员，是否非法剥夺公民的宗教信仰自由，是否侵犯少数民族风俗习惯，是否情节严重。"] },
   fun f =>
     (f.isStateOrganPersonnel.and
       (f.illegallyDeprivesReligiousFreedom.or f.infringesMinorityCustoms)).and
       f.seriousCircumstances⟩

theorem art251_religious_freedom_and_ethnic_customs_elements_iff
    (f : ReligiousFreedomAndEthnicCustomsFacts) :
    art251ReligiousFreedomAndEthnicCustomsElements.expected f = .established ↔
      f.isStateOrganPersonnel = .established ∧
      (f.illegallyDeprivesReligiousFreedom = .established ∨
        f.infringesMinorityCustoms = .established) ∧
      f.seriousCircumstances = .established := by
  unfold art251ReligiousFreedomAndEthnicCustomsElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art251_religious_freedom_and_ethnic_customs_elements_negated_iff
    (f : ReligiousFreedomAndEthnicCustomsFacts) :
    art251ReligiousFreedomAndEthnicCustomsElements.expected f = .negated ↔
      f.isStateOrganPersonnel = .negated ∨
      (f.illegallyDeprivesReligiousFreedom = .negated ∧
        f.infringesMinorityCustoms = .negated) ∨
      f.seriousCircumstances = .negated := by
  unfold art251ReligiousFreedomAndEthnicCustomsElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art251_religious_freedom_and_ethnic_customs_elements_edges :
    art251ReligiousFreedomAndEthnicCustomsElements.expected ⟨.established, .established, .negated, .established⟩ = .established ∧
    art251ReligiousFreedomAndEthnicCustomsElements.expected ⟨.established, .negated, .established, .established⟩ = .established ∧
    art251ReligiousFreedomAndEthnicCustomsElements.expected ⟨.negated, .established, .negated, .established⟩ = .negated ∧
    art251ReligiousFreedomAndEthnicCustomsElements.expected ⟨.established, .negated, .negated, .established⟩ = .negated ∧
    art251ReligiousFreedomAndEthnicCustomsElements.expected ⟨.established, .established, .negated, .negated⟩ = .negated ∧
    art251ReligiousFreedomAndEthnicCustomsElements.expected ⟨.established, .undetermined, .negated, .established⟩ = .undetermined ∧
    art251ReligiousFreedomAndEthnicCustomsElements.expected ⟨.undetermined, .established, .negated, .established⟩ = .undetermined := by
  decide

/-! ## 二、第251条有期徒刑幅度：二年以下 = 6–24 个月（第45条、第99条） -/

@[legal_model] structure ReligiousFreedomAndEthnicCustomsFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art251FixedTermBounds :
    LegalModel (ReligiousFreedomAndEthnicCustomsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 251 "1"
       "处二年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第251条二年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故二年以下以24个月为上界且包括24个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第251条“二年以下有期徒刑”的宣告刑月数须在 6 至 24 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第251条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 24))⟩

theorem art251_fixed_term_bounds_iff (f : ReligiousFreedomAndEthnicCustomsFixedTermFacts) :
    art251FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 24 := by
  unfold art251FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art251_fixed_term_bounds_negated_iff (f : ReligiousFreedomAndEthnicCustomsFixedTermFacts) :
    art251FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 24 < f.sentencedMonths := by
  unfold art251FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art251_fixed_term_bounds_edges :
    art251FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art251FixedTermBounds.expected ⟨6⟩ = .established ∧
    art251FixedTermBounds.expected ⟨24⟩ = .established ∧
    art251FixedTermBounds.expected ⟨25⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art251ReligiousFreedomAndEthnicCustomsElements.reading.source.provision.article.base,
        art251ReligiousFreedomAndEthnicCustomsElements.reading.source.provision.paragraph),
      (art251FixedTermBounds.reading.source.provision.article.base,
        art251FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(251, "1"), (251, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art251FixedTermBounds.supporting.map (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalReligiousFreedomAndEthnicCustoms
