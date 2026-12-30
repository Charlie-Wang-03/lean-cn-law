import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百二十九条、第一百三十条：丢失枪支不报罪与非法携带枪支、弹药、管制刀具、危险物品危及公共安全罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第二章：
- 第一百二十九条：依法配备公务用枪的人员，丢失枪支不及时报告，造成严重后果的，
  处三年以下有期徒刑或者拘役。
- 第一百三十条：非法携带枪支、弹药、管制刀具或者爆炸性、易燃性、放射性、毒害性、腐蚀性物品，
  进入公共场所或者公共交通工具，危及公共安全，情节严重的，
  处三年以下有期徒刑、拘役或者管制。

本模块按「构成要件 → 有期徒刑幅度」核验两条：
第129条四要件并存（依法配备公务用枪的人员、丢失枪支、不及时报告、造成严重后果）；
第130条要件为非法携带法定危险物品、进入公共场所或者公共交通工具（二者择一）、
危及公共安全、情节严重；有期徒刑月数依第45条与第99条核定（三年以下 = 6 至 36 个月），
拘役与管制不在本模型。

本模块不认定立法缺陷。“依法配备公务用枪的人员”的范围、“丢失枪支”“不及时报告”
“造成严重后果”的认定、“管制刀具”“其他危险物品”的外延、“公共场所”“公共交通工具”
的范围及“情节严重”的标准，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalGunDangerousItemsPublicSafety

open CnLaw CnLaw.Organization

/-! ## 一、第129条：丢失枪支不报罪的构成要件 -/

@[legal_model] structure LostGunFailureToReportFacts where
  /-- 依法配备公务用枪的人员。 -/
  legallyEquippedPublicGunPersonnel : FactStatus
  /-- 丢失枪支。 -/
  losesGun : FactStatus
  /-- 不及时报告。 -/
  failsToReportTimely : FactStatus
  /-- 造成严重后果。 -/
  seriousConsequence : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art129LostGunFailureToReportElements :
    LegalModel (LostGunFailureToReportFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 129 "1"
       "依法配备公务用枪的人员，丢失枪支不及时报告，造成严重后果的，处三年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "依法配备公务用枪的人员，丢失枪支不及时报告，且造成严重后果的，第129条丢失枪支不报罪的构成要件成立；四要件之一不成立的不成立。"
     scopeNote := "只核第129条的构成要件：依法配备公务用枪的人员、丢失枪支、不及时报告、造成严重后果四者并存时成立；“依法配备公务用枪的人员”的范围、丢失与及时报告的认定、严重后果的标准由外部事实或有权解释核定。"
     externalFacts := ["是否依法配备公务用枪的人员，是否丢失枪支，是否不及时报告，是否造成严重后果。"] },
   fun f => ((f.legallyEquippedPublicGunPersonnel.and f.losesGun).and f.failsToReportTimely).and f.seriousConsequence⟩

theorem art129_lost_gun_failure_to_report_elements_iff (f : LostGunFailureToReportFacts) :
    art129LostGunFailureToReportElements.expected f = .established ↔
      f.legallyEquippedPublicGunPersonnel = .established ∧
        f.losesGun = .established ∧
          f.failsToReportTimely = .established ∧
            f.seriousConsequence = .established := by
  unfold art129LostGunFailureToReportElements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art129_lost_gun_failure_to_report_elements_negated_iff (f : LostGunFailureToReportFacts) :
    art129LostGunFailureToReportElements.expected f = .negated ↔
      f.legallyEquippedPublicGunPersonnel = .negated ∨
        f.losesGun = .negated ∨
          f.failsToReportTimely = .negated ∨
            f.seriousConsequence = .negated := by
  unfold art129LostGunFailureToReportElements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art129_lost_gun_failure_to_report_elements_edges :
    art129LostGunFailureToReportElements.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art129LostGunFailureToReportElements.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art129LostGunFailureToReportElements.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art129LostGunFailureToReportElements.expected ⟨.established, .established, .undetermined, .established⟩ = .undetermined ∧
    art129LostGunFailureToReportElements.expected ⟨.negated, .established, .established, .established⟩ = .negated := by
  decide

/-! ## 二、第130条：非法携带危险物品危及公共安全罪的构成要件 -/

@[legal_model] structure CarryingDangerousItemsFacts where
  /-- 非法携带枪支、弹药、管制刀具或者爆炸性、易燃性、放射性、毒害性、腐蚀性物品。 -/
  illegallyCarriesDangerousItem : FactStatus
  /-- 进入公共场所。 -/
  entersPublicPlace : FactStatus
  /-- 进入公共交通工具。 -/
  entersPublicTransport : FactStatus
  /-- 危及公共安全。 -/
  endangersPublicSafety : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art130CarryingDangerousItemsElements :
    LegalModel (CarryingDangerousItemsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 130 "1"
       "非法携带枪支、弹药、管制刀具或者爆炸性、易燃性、放射性、毒害性、腐蚀性物品，进入公共场所或者公共交通工具，危及公共安全，情节严重的，处三年以下有期徒刑、拘役或者管制。"
     methods := [.literal]
     conclusion := "非法携带枪支、弹药、管制刀具或者爆炸性、易燃性、放射性、毒害性、腐蚀性物品，进入公共场所或者公共交通工具，危及公共安全，情节严重的，第130条非法携带枪支、弹药、管制刀具、危险物品危及公共安全罪的构成要件成立；要件之一不成立的不成立。"
     scopeNote := "只核第130条的构成要件：非法携带法定危险物品、进入公共场所或者公共交通工具（二者择一）、危及公共安全、情节严重；管制刀具与其他危险物品的外延、公共场所与公共交通工具的范围、情节严重的标准由外部事实或有权解释核定。"
     externalFacts := ["是否非法携带法定危险物品，是否进入公共场所或者公共交通工具，是否危及公共安全，是否情节严重。"] },
   fun f =>
     ((f.illegallyCarriesDangerousItem.and (f.entersPublicPlace.or f.entersPublicTransport)).and
        f.endangersPublicSafety).and f.seriousCircumstances⟩

theorem art130_carrying_dangerous_items_elements_iff (f : CarryingDangerousItemsFacts) :
    art130CarryingDangerousItemsElements.expected f = .established ↔
      f.illegallyCarriesDangerousItem = .established ∧
        (f.entersPublicPlace = .established ∨ f.entersPublicTransport = .established) ∧
          f.endangersPublicSafety = .established ∧
            f.seriousCircumstances = .established := by
  unfold art130CarryingDangerousItemsElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art130_carrying_dangerous_items_elements_negated_iff (f : CarryingDangerousItemsFacts) :
    art130CarryingDangerousItemsElements.expected f = .negated ↔
      f.illegallyCarriesDangerousItem = .negated ∨
        (f.entersPublicPlace = .negated ∧ f.entersPublicTransport = .negated) ∨
          f.endangersPublicSafety = .negated ∨
            f.seriousCircumstances = .negated := by
  unfold art130CarryingDangerousItemsElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art130_carrying_dangerous_items_elements_edges :
    art130CarryingDangerousItemsElements.expected
        ⟨.established, .established, .negated, .established, .established⟩ = .established ∧
    art130CarryingDangerousItemsElements.expected
        ⟨.established, .negated, .established, .established, .established⟩ = .established ∧
    art130CarryingDangerousItemsElements.expected
        ⟨.established, .negated, .negated, .established, .established⟩ = .negated ∧
    art130CarryingDangerousItemsElements.expected
        ⟨.established, .established, .negated, .established, .negated⟩ = .negated ∧
    art130CarryingDangerousItemsElements.expected
        ⟨.established, .undetermined, .negated, .established, .established⟩ = .undetermined ∧
    art130CarryingDangerousItemsElements.expected
        ⟨.negated, .established, .established, .established, .established⟩ = .negated := by
  decide

/-! ## 三、第129、130条有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure GunDangerousItemsFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art129FixedTermBounds :
    LegalModel (GunDangerousItemsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 129 "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第129条“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；“或者拘役”的拘役不在本模型。"
     scopeNote := "只核第129条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art129_fixed_term_bounds_iff (f : GunDangerousItemsFixedTermFacts) :
    art129FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art129FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art129_fixed_term_bounds_negated_iff (f : GunDangerousItemsFixedTermFacts) :
    art129FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art129FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art129_fixed_term_bounds_edges :
    art129FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art129FixedTermBounds.expected ⟨6⟩ = .established ∧
    art129FixedTermBounds.expected ⟨36⟩ = .established ∧
    art129FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art130FixedTermBounds :
    LegalModel (GunDangerousItemsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 130 "1"
       "处三年以下有期徒刑、拘役或者管制"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第130条“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制不在本模型。"
     scopeNote := "只核第130条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art130_fixed_term_bounds_iff (f : GunDangerousItemsFixedTermFacts) :
    art130FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art130FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art130_fixed_term_bounds_negated_iff (f : GunDangerousItemsFixedTermFacts) :
    art130FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art130FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art130_fixed_term_bounds_edges :
    art130FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art130FixedTermBounds.expected ⟨6⟩ = .established ∧
    art130FixedTermBounds.expected ⟨36⟩ = .established ∧
    art130FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art129LostGunFailureToReportElements.reading.source.provision.article.base,
        art129LostGunFailureToReportElements.reading.source.provision.paragraph),
      (art130CarryingDangerousItemsElements.reading.source.provision.article.base,
        art130CarryingDangerousItemsElements.reading.source.provision.paragraph),
      (art129FixedTermBounds.reading.source.provision.article.base,
        art129FixedTermBounds.reading.source.provision.paragraph),
      (art130FixedTermBounds.reading.source.provision.article.base,
        art130FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(129, "1"), (130, "1"), (129, "1"), (130, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art129FixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art130FixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalGunDangerousItemsPublicSafety
