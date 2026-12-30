import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百零一条：聚众淫乱罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
聚众进行淫乱活动的，对首要分子或者多次参加的，处五年以下有期徒刑、拘役或者管制。
引诱未成年人参加聚众淫乱活动的，依照前款的规定从重处罚。

本模块按「第1款构成要件 → 第1款有期徒刑幅度 → 第2款引诱未成年人从重」核验第301条：
第1款构成要件为“聚众进行淫乱活动 ∧（首要分子 ∨ 多次参加）”；
第1款有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月），拘役、管制不在本模型；
第2款以“引诱未成年人 ∧ 参加聚众淫乱活动”为条件，依照第1款的规定从重处罚。

本模块不认定立法缺陷。“聚众进行淫乱活动”“首要分子”“多次参加”“引诱未成年人”“从重处罚”的认定与裁量、
自首立功、数罪并罚，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalGroupPromiscuity

open CnLaw CnLaw.Organization

/-! ## 一、第301条第1款：聚众淫乱罪的构成要件 -/

@[legal_model] structure GroupPromiscuityFacts where
  /-- 聚众进行淫乱活动。 -/
  conductsGroupPromiscuousActivity : FactStatus
  /-- 首要分子。 -/
  isPrincipal : FactStatus
  /-- 多次参加。 -/
  isRepeatedParticipant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art301GroupPromiscuityElements :
    LegalModel (GroupPromiscuityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 301 "1"
       "聚众进行淫乱活动的，对首要分子或者多次参加的，处五年以下有期徒刑、拘役或者管制。"
     methods := [.literal]
     conclusion := "聚众进行淫乱活动，对首要分子或者多次参加的，第301条第1款聚众淫乱罪的构成要件成立；聚众活动或主体身份不成立的不成立。"
     scopeNote := "只核第301条第1款的构成要件：聚众进行淫乱活动 ∧（首要分子 ∨ 多次参加）；“聚众进行淫乱活动”“首要分子”“多次参加”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否聚众进行淫乱活动，是否首要分子，是否多次参加。"] },
   fun f =>
     f.conductsGroupPromiscuousActivity.and
       (f.isPrincipal.or f.isRepeatedParticipant)⟩

theorem art301_group_promiscuity_elements_iff (f : GroupPromiscuityFacts) :
    art301GroupPromiscuityElements.expected f = .established ↔
      f.conductsGroupPromiscuousActivity = .established ∧
        (f.isPrincipal = .established ∨ f.isRepeatedParticipant = .established) := by
  unfold art301GroupPromiscuityElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art301_group_promiscuity_elements_negated_iff (f : GroupPromiscuityFacts) :
    art301GroupPromiscuityElements.expected f = .negated ↔
      f.conductsGroupPromiscuousActivity = .negated ∨
        (f.isPrincipal = .negated ∧ f.isRepeatedParticipant = .negated) := by
  unfold art301GroupPromiscuityElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art301_group_promiscuity_elements_edges :
    art301GroupPromiscuityElements.expected ⟨.established, .established, .negated⟩ = .established ∧
    art301GroupPromiscuityElements.expected ⟨.established, .negated, .established⟩ = .established ∧
    art301GroupPromiscuityElements.expected ⟨.negated, .established, .negated⟩ = .negated ∧
    art301GroupPromiscuityElements.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art301GroupPromiscuityElements.expected ⟨.established, .undetermined, .negated⟩ = .undetermined ∧
    art301GroupPromiscuityElements.expected ⟨.undetermined, .established, .negated⟩ = .undetermined := by
  decide

/-! ## 二、第301条第1款有期徒刑幅度：五年以下 = 6–60 个月（第45条、第99条） -/

@[legal_model] structure GroupPromiscuityFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art301FixedTermBounds :
    LegalModel (GroupPromiscuityFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 301 "1"
       "处五年以下有期徒刑、拘役或者管制"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第301条第1款五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第301条第1款“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役、管制不在本模型。"
     scopeNote := "只核第301条第1款有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art301_fixed_term_bounds_iff (f : GroupPromiscuityFixedTermFacts) :
    art301FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art301FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art301_fixed_term_bounds_negated_iff (f : GroupPromiscuityFixedTermFacts) :
    art301FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art301FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art301_fixed_term_bounds_edges :
    art301FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art301FixedTermBounds.expected ⟨6⟩ = .established ∧
    art301FixedTermBounds.expected ⟨60⟩ = .established ∧
    art301FixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

/-! ## 三、第301条第2款：引诱未成年人参加聚众淫乱活动从重处罚 -/

@[legal_model] structure LuringMinorFacts where
  /-- 引诱未成年人。 -/
  luresMinor : FactStatus
  /-- 参加聚众淫乱活动。 -/
  joinsPromiscuousActivity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art301LuringMinorAggravation :
    LegalModel (LuringMinorFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 301 "2"
       "引诱未成年人参加聚众淫乱活动的，依照前款的规定从重处罚。"
     methods := [.literal]
     conclusion := "引诱未成年人参加聚众淫乱活动的，第301条第2款成立，依照第1款的规定从重处罚。"
     scopeNote := "只核第301条第2款的适用条件：引诱未成年人 ∧ 参加聚众淫乱活动；“引诱未成年人”“从重处罚”的认定与裁量由外部规范或事实核定；依第1款处罚，故沿用第1款的构成要件与有期徒刑幅度。"
     externalFacts := ["是否引诱未成年人，是否参加聚众淫乱活动。"] },
   fun f => f.luresMinor.and f.joinsPromiscuousActivity⟩

theorem art301_luring_minor_aggravation_iff (f : LuringMinorFacts) :
    art301LuringMinorAggravation.expected f = .established ↔
      f.luresMinor = .established ∧ f.joinsPromiscuousActivity = .established := by
  unfold art301LuringMinorAggravation
  simp only [FactStatus.and_eq_established_iff]

theorem art301_luring_minor_aggravation_negated_iff (f : LuringMinorFacts) :
    art301LuringMinorAggravation.expected f = .negated ↔
      f.luresMinor = .negated ∨ f.joinsPromiscuousActivity = .negated := by
  unfold art301LuringMinorAggravation
  simp only [FactStatus.and_eq_negated_iff]

theorem art301_luring_minor_aggravation_edges :
    art301LuringMinorAggravation.expected ⟨.established, .established⟩ = .established ∧
    art301LuringMinorAggravation.expected ⟨.negated, .established⟩ = .negated ∧
    art301LuringMinorAggravation.expected ⟨.established, .negated⟩ = .negated ∧
    art301LuringMinorAggravation.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art301GroupPromiscuityElements.reading.source.provision.article.base,
        art301GroupPromiscuityElements.reading.source.provision.paragraph),
      (art301FixedTermBounds.reading.source.provision.article.base,
        art301FixedTermBounds.reading.source.provision.paragraph),
      (art301LuringMinorAggravation.reading.source.provision.article.base,
        art301LuringMinorAggravation.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(301, "1"), (301, "1"), (301, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art301FixedTermBounds.supporting.map (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalGroupPromiscuity
