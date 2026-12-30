import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百九十九条：侮辱国旗、国徽、国歌罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
在公共场合，故意以焚烧、毁损、涂划、玷污、践踏等方式侮辱中华人民共和国国旗、国徽的，
处三年以下有期徒刑、拘役、管制或者剥夺政治权利。
在公共场合，故意篡改中华人民共和国国歌歌词、曲谱，以歪曲、贬损方式奏唱国歌，
或者以其他方式侮辱国歌，情节严重的，依照前款的规定处罚。

本模块按「第1款构成要件 → 第1款有期徒刑幅度 → 第2款构成要件 → 第2款依前款处罚的幅度」核验第299条：
第1款构成要件为“在公共场合 ∧ 故意以焚烧、毁损、涂划、玷污、践踏等方式侮辱国旗、国徽”；
第1款有期徒刑月数依第45条与第99条核定（三年以下 = 6 至 36 个月）；
第2款构成要件为“在公共场合 ∧ 故意篡改国歌歌词、曲谱，以歪曲、贬损方式奏唱国歌，或者以其他方式侮辱国歌 ∧ 情节严重”，
依照第1款的规定处罚，故适用同一有期徒刑幅度（6–36）。

本模块不认定立法缺陷。“在公共场合”“焚烧、毁损、涂划、玷污、践踏等方式”“侮辱”“篡改”“歪曲、贬损”
“其他方式”“情节严重”的认定、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalInsultingNationalSymbols

open CnLaw CnLaw.Organization

/-! ## 一、第299条第1款：侮辱国旗、国徽罪的构成要件 -/

@[legal_model] structure InsultingFlagEmblemFacts where
  /-- 在公共场合。 -/
  inPublicPlace : FactStatus
  /-- 故意以焚烧、毁损、涂划、玷污、践踏等方式侮辱中华人民共和国国旗、国徽。 -/
  insultsFlagOrEmblem : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art299FlagEmblemElements :
    LegalModel (InsultingFlagEmblemFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 299 "1"
       "在公共场合，故意以焚烧、毁损、涂划、玷污、践踏等方式侮辱中华人民共和国国旗、国徽的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利。"
     methods := [.literal]
     conclusion := "在公共场合，故意以焚烧、毁损、涂划、玷污、践踏等方式侮辱中华人民共和国国旗、国徽的，第299条第1款构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第299条第1款的构成要件：在公共场合 ∧ 故意以焚烧、毁损、涂划、玷污、践踏等方式侮辱国旗、国徽；“在公共场合”“焚烧、毁损、涂划、玷污、践踏等方式”“侮辱”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否在公共场合，是否故意以焚烧、毁损、涂划、玷污、践踏等方式侮辱国旗、国徽。"] },
   fun f => f.inPublicPlace.and f.insultsFlagOrEmblem⟩

theorem art299_flag_emblem_elements_iff (f : InsultingFlagEmblemFacts) :
    art299FlagEmblemElements.expected f = .established ↔
      f.inPublicPlace = .established ∧ f.insultsFlagOrEmblem = .established := by
  unfold art299FlagEmblemElements
  simp only [FactStatus.and_eq_established_iff]

theorem art299_flag_emblem_elements_negated_iff (f : InsultingFlagEmblemFacts) :
    art299FlagEmblemElements.expected f = .negated ↔
      f.inPublicPlace = .negated ∨ f.insultsFlagOrEmblem = .negated := by
  unfold art299FlagEmblemElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art299_flag_emblem_elements_edges :
    art299FlagEmblemElements.expected ⟨.established, .established⟩ = .established ∧
    art299FlagEmblemElements.expected ⟨.negated, .established⟩ = .negated ∧
    art299FlagEmblemElements.expected ⟨.established, .negated⟩ = .negated ∧
    art299FlagEmblemElements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第299条第1款有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure InsultingSymbolsFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art299FlagEmblemFixedTermBounds :
    LegalModel (InsultingSymbolsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 299 "1"
       "处三年以下有期徒刑、拘役、管制或者剥夺政治权利"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第299条第1款三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第299条第1款“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制、剥夺政治权利不在本模型。"
     scopeNote := "只核第299条第1款有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制、剥夺政治权利等主刑与附加刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art299_flag_emblem_fixed_term_bounds_iff (f : InsultingSymbolsFixedTermFacts) :
    art299FlagEmblemFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art299FlagEmblemFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art299_flag_emblem_fixed_term_bounds_negated_iff (f : InsultingSymbolsFixedTermFacts) :
    art299FlagEmblemFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art299FlagEmblemFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art299_flag_emblem_fixed_term_bounds_edges :
    art299FlagEmblemFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art299FlagEmblemFixedTermBounds.expected ⟨6⟩ = .established ∧
    art299FlagEmblemFixedTermBounds.expected ⟨36⟩ = .established ∧
    art299FlagEmblemFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

/-! ## 三、第299条第2款：侮辱国歌罪的构成要件 -/

@[legal_model] structure InsultingAnthemFacts where
  /-- 在公共场合。 -/
  inPublicPlace : FactStatus
  /-- 故意篡改国歌歌词、曲谱，以歪曲、贬损方式奏唱国歌，或者以其他方式侮辱国歌。 -/
  insultsAnthem : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art299AnthemElements :
    LegalModel (InsultingAnthemFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 299 "2"
       "在公共场合，故意篡改中华人民共和国国歌歌词、曲谱，以歪曲、贬损方式奏唱国歌，或者以其他方式侮辱国歌，情节严重的，依照前款的规定处罚。"
     methods := [.literal]
     conclusion := "在公共场合，故意篡改国歌歌词、曲谱，以歪曲、贬损方式奏唱国歌，或者以其他方式侮辱国歌，情节严重的，第299条第2款侮辱国歌罪构成要件成立；任一要件不成立的不成立。"
     scopeNote := "只核第299条第2款的构成要件：在公共场合 ∧ 故意篡改国歌歌词、曲谱，以歪曲、贬损方式奏唱国歌，或者以其他方式侮辱国歌 ∧ 情节严重；“在公共场合”“篡改”“歪曲、贬损”“其他方式”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否在公共场合，是否故意篡改国歌歌词、曲谱、以歪曲、贬损方式奏唱国歌或以其他方式侮辱国歌，是否情节严重。"] },
   fun f =>
     (f.inPublicPlace.and f.insultsAnthem).and f.seriousCircumstances⟩

theorem art299_anthem_elements_iff (f : InsultingAnthemFacts) :
    art299AnthemElements.expected f = .established ↔
      f.inPublicPlace = .established ∧ f.insultsAnthem = .established ∧
        f.seriousCircumstances = .established := by
  unfold art299AnthemElements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art299_anthem_elements_negated_iff (f : InsultingAnthemFacts) :
    art299AnthemElements.expected f = .negated ↔
      f.inPublicPlace = .negated ∨ f.insultsAnthem = .negated ∨
        f.seriousCircumstances = .negated := by
  unfold art299AnthemElements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art299_anthem_elements_edges :
    art299AnthemElements.expected ⟨.established, .established, .established⟩ = .established ∧
    art299AnthemElements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art299AnthemElements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art299AnthemElements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art299AnthemElements.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 四、第299条第2款：依照前款的规定处罚，适用同一有期徒刑幅度（6–36 个月） -/

@[legal_model] def art299AnthemFixedTermBounds :
    LegalModel (InsultingSymbolsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 299 "2"
       "情节严重的，依照前款的规定处罚"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 299 "1"
         "处三年以下有期徒刑、拘役、管制或者剥夺政治权利",
         .relatedProvision,
         "第299条第2款明定依照第1款的规定处罚，故第2款法定刑同第1款三年以下有期徒刑、拘役、管制或者剥夺政治权利。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第299条三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第299条第2款依照第1款的规定处罚，其有期徒刑宣告月数同样须在 6 至 36 个月之间（含本数）；拘役、管制、剥夺政治权利不在本模型。"
     scopeNote := "只核第299条第2款依前款处罚所适用的有期徒刑闭区间（第1款三年以下、第45条六个月下限、第99条以下包括本数）；拘役、管制、剥夺政治权利不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art299_anthem_fixed_term_bounds_iff (f : InsultingSymbolsFixedTermFacts) :
    art299AnthemFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art299AnthemFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art299_anthem_fixed_term_bounds_negated_iff (f : InsultingSymbolsFixedTermFacts) :
    art299AnthemFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art299AnthemFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art299_anthem_fixed_term_bounds_edges :
    art299AnthemFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art299AnthemFixedTermBounds.expected ⟨6⟩ = .established ∧
    art299AnthemFixedTermBounds.expected ⟨36⟩ = .established ∧
    art299AnthemFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art299FlagEmblemElements.reading.source.provision.article.base,
        art299FlagEmblemElements.reading.source.provision.paragraph),
      (art299FlagEmblemFixedTermBounds.reading.source.provision.article.base,
        art299FlagEmblemFixedTermBounds.reading.source.provision.paragraph),
      (art299AnthemElements.reading.source.provision.article.base,
        art299AnthemElements.reading.source.provision.paragraph),
      (art299AnthemFixedTermBounds.reading.source.provision.article.base,
        art299AnthemFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(299, "1"), (299, "1"), (299, "2"), (299, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条；第2款另援引第1款），防止辅助法源条文错位。
example :
    [art299FlagEmblemFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art299AnthemFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [299, 45, 99]] := rfl

end CnLaw.Semantics.CriminalInsultingNationalSymbols
