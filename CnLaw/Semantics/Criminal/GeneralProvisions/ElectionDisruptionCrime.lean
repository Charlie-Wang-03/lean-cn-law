import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百五十六条：破坏选举罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第四章：
在选举各级人民代表大会代表和国家机关领导人员时，以暴力、威胁、欺骗、贿赂、伪造选举文件、虚报选举票数等手段
破坏选举或者妨害选民和代表自由行使选举权和被选举权，情节严重的，
处三年以下有期徒刑、拘役或者剥夺政治权利。

本模块按「构成要件 → 有期徒刑幅度」核验第256条：
构成要件为“在选举各级人民代表大会代表和国家机关领导人员时 ∧ 以法定手段（暴力、威胁、欺骗、贿赂、
伪造选举文件、虚报选举票数等）∧ 破坏选举或者妨害选民和代表自由行使选举权和被选举权 ∧ 情节严重”；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月）；
拘役、剥夺政治权利不在本模型。

本模块不认定立法缺陷。各项手段、破坏选举或妨害自由行使选举权和被选举权、情节严重、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalElectionDisruption

open CnLaw CnLaw.Organization

/-! ## 一、第256条：破坏选举罪的构成要件 -/

@[legal_model] structure ElectionDisruptionFacts where
  /-- 在选举各级人民代表大会代表和国家机关领导人员时。 -/
  duringElection : FactStatus
  /-- 以暴力、威胁、欺骗、贿赂、伪造选举文件、虚报选举票数等手段。 -/
  usesProhibitedMeans : FactStatus
  /-- 破坏选举或者妨害选民和代表自由行使选举权和被选举权。 -/
  disruptsElectionOrFreeExercise : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art256ElectionDisruptionElements :
    LegalModel (ElectionDisruptionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 256 "1"
       "在选举各级人民代表大会代表和国家机关领导人员时，以暴力、威胁、欺骗、贿赂、伪造选举文件、虚报选举票数等手段破坏选举或者妨害选民和代表自由行使选举权和被选举权，情节严重的，处三年以下有期徒刑、拘役或者剥夺政治权利。"
     methods := [.literal]
     conclusion := "在选举各级人民代表大会代表和国家机关领导人员时，以法定手段破坏选举或者妨害选民和代表自由行使选举权和被选举权，且情节严重的，第256条破坏选举罪的构成要件成立；四要件之一不成立的不成立。"
     scopeNote := "只核第256条的构成要件：选举期间、法定手段、破坏选举或者妨害选民和代表自由行使选举权和被选举权、情节严重四者并存时成立；各项手段与情节的认定由外部事实或有权解释核定。"
     externalFacts := ["是否在选举各级人民代表大会代表和国家机关领导人员时，是否以暴力、威胁、欺骗、贿赂、伪造选举文件、虚报选举票数等手段，是否破坏选举或者妨害选民和代表自由行使选举权和被选举权，是否情节严重。"] },
   fun f => ((f.duringElection.and f.usesProhibitedMeans).and f.disruptsElectionOrFreeExercise).and f.seriousCircumstances⟩

theorem art256_election_disruption_elements_iff (f : ElectionDisruptionFacts) :
    art256ElectionDisruptionElements.expected f = .established ↔
      f.duringElection = .established ∧ f.usesProhibitedMeans = .established ∧
        f.disruptsElectionOrFreeExercise = .established ∧
          f.seriousCircumstances = .established := by
  unfold art256ElectionDisruptionElements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art256_election_disruption_elements_negated_iff (f : ElectionDisruptionFacts) :
    art256ElectionDisruptionElements.expected f = .negated ↔
      f.duringElection = .negated ∨ f.usesProhibitedMeans = .negated ∨
        f.disruptsElectionOrFreeExercise = .negated ∨
          f.seriousCircumstances = .negated := by
  unfold art256ElectionDisruptionElements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art256_election_disruption_elements_edges :
    art256ElectionDisruptionElements.expected
        ⟨.established, .established, .established, .established⟩ = .established ∧
    art256ElectionDisruptionElements.expected
        ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art256ElectionDisruptionElements.expected
        ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art256ElectionDisruptionElements.expected
        ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art256ElectionDisruptionElements.expected
        ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art256ElectionDisruptionElements.expected
        ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第256条有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure ElectionDisruptionFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art256FixedTermBounds :
    LegalModel (ElectionDisruptionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 256 "1"
       "处三年以下有期徒刑、拘役或者剥夺政治权利"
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
     conclusion := "第256条“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、剥夺政治权利不在本模型。"
     scopeNote := "只核第256条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、剥夺政治权利等主刑与附加刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art256_fixed_term_bounds_iff (f : ElectionDisruptionFixedTermFacts) :
    art256FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art256FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art256_fixed_term_bounds_negated_iff (f : ElectionDisruptionFixedTermFacts) :
    art256FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art256FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art256_fixed_term_bounds_edges :
    art256FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art256FixedTermBounds.expected ⟨6⟩ = .established ∧
    art256FixedTermBounds.expected ⟨36⟩ = .established ∧
    art256FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art256ElectionDisruptionElements.reading.source.provision.article.base,
        art256ElectionDisruptionElements.reading.source.provision.paragraph),
      (art256FixedTermBounds.reading.source.provision.article.base,
        art256FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) = [(256, "1"), (256, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art256FixedTermBounds.supporting.map (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalElectionDisruption
