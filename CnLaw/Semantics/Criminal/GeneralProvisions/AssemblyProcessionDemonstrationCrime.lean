import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百九十六条：非法集会、游行、示威罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
举行集会、游行、示威，未依照法律规定申请或者申请未获许可，或者未按照主管机关许可的起止时间、
地点、路线进行，又拒不服从解散命令，严重破坏社会秩序的，对集会、游行、示威的负责人和直接责任人员，
处五年以下有期徒刑、拘役、管制或者剥夺政治权利。

本模块按「构成要件 → 有期徒刑幅度」核验第296条：
构成要件为“举行集会、游行、示威 ∧（未依照法律规定申请或者申请未获许可 ∨ 未按照主管机关许可的起止时间、地点、路线进行）∧
拒不服从解散命令 ∧ 严重破坏社会秩序 ∧ 负责人和直接责任人员”；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月），拘役、管制、剥夺政治权利不在本模型。

本模块不认定立法缺陷。“举行集会、游行、示威”“未依照法律规定申请或者申请未获许可”“未按照主管机关许可的
起止时间、地点、路线进行”“拒不服从解散命令”“严重破坏社会秩序”“负责人和直接责任人员”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalAssemblyProcessionDemonstration

open CnLaw CnLaw.Organization

/-! ## 一、第296条：非法集会、游行、示威罪的构成要件 -/

@[legal_model] structure AssemblyProcessionDemonstrationFacts where
  /-- 举行集会、游行、示威。 -/
  holdsAssemblyProcessionDemonstration : FactStatus
  /-- 未依照法律规定申请或者申请未获许可。 -/
  failsToApplyOrApplicationDenied : FactStatus
  /-- 未按照主管机关许可的起止时间、地点、路线进行。 -/
  deviatesFromPermittedTimePlaceRoute : FactStatus
  /-- 拒不服从解散命令。 -/
  refusesToObeyDisbandOrder : FactStatus
  /-- 严重破坏社会秩序。 -/
  seriouslyDisruptsSocialOrder : FactStatus
  /-- 集会、游行、示威的负责人和直接责任人员。 -/
  isOrganizerOrDirectlyResponsiblePerson : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art296AssemblyProcessionElements :
    LegalModel (AssemblyProcessionDemonstrationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 296 "1"
       "举行集会、游行、示威，未依照法律规定申请或者申请未获许可，或者未按照主管机关许可的起止时间、地点、路线进行，又拒不服从解散命令，严重破坏社会秩序的，对集会、游行、示威的负责人和直接责任人员，处五年以下有期徒刑、拘役、管制或者剥夺政治权利。"
     methods := [.literal]
     conclusion := "举行集会、游行、示威，未依照法律规定申请或者申请未获许可，或者未按照主管机关许可的起止时间、地点、路线进行，又拒不服从解散命令，严重破坏社会秩序的，对负责人和直接责任人员，第296条非法集会、游行、示威罪的构成要件成立；任一要件不成立的不成立。"
     scopeNote := "只核第296条的构成要件：举行集会、游行、示威 ∧（未依照法律规定申请或者申请未获许可 ∨ 未按照主管机关许可的起止时间、地点、路线进行）∧ 拒不服从解散命令 ∧ 严重破坏社会秩序 ∧ 负责人和直接责任人员；“举行集会、游行、示威”“未依照法律规定申请或者申请未获许可”“未按照主管机关许可的起止时间、地点、路线进行”“拒不服从解散命令”“严重破坏社会秩序”“负责人和直接责任人员”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否举行集会、游行、示威，是否未依照法律规定申请或者申请未获许可，是否未按照主管机关许可的起止时间、地点、路线进行，是否拒不服从解散命令，是否严重破坏社会秩序，是否负责人和直接责任人员。"] },
   fun f =>
     ((((f.holdsAssemblyProcessionDemonstration.and
       (f.failsToApplyOrApplicationDenied.or f.deviatesFromPermittedTimePlaceRoute)).and
       f.refusesToObeyDisbandOrder).and f.seriouslyDisruptsSocialOrder).and
       f.isOrganizerOrDirectlyResponsiblePerson)⟩

theorem art296_assembly_procession_elements_iff (f : AssemblyProcessionDemonstrationFacts) :
    art296AssemblyProcessionElements.expected f = .established ↔
      f.holdsAssemblyProcessionDemonstration = .established ∧
        (f.failsToApplyOrApplicationDenied = .established ∨
          f.deviatesFromPermittedTimePlaceRoute = .established) ∧
        f.refusesToObeyDisbandOrder = .established ∧
        f.seriouslyDisruptsSocialOrder = .established ∧
        f.isOrganizerOrDirectlyResponsiblePerson = .established := by
  unfold art296AssemblyProcessionElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art296_assembly_procession_elements_negated_iff (f : AssemblyProcessionDemonstrationFacts) :
    art296AssemblyProcessionElements.expected f = .negated ↔
      f.holdsAssemblyProcessionDemonstration = .negated ∨
        (f.failsToApplyOrApplicationDenied = .negated ∧
          f.deviatesFromPermittedTimePlaceRoute = .negated) ∨
        f.refusesToObeyDisbandOrder = .negated ∨
        f.seriouslyDisruptsSocialOrder = .negated ∨
        f.isOrganizerOrDirectlyResponsiblePerson = .negated := by
  unfold art296AssemblyProcessionElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art296_assembly_procession_elements_edges :
    art296AssemblyProcessionElements.expected ⟨.established, .established, .negated, .established, .established, .established⟩ = .established ∧
    art296AssemblyProcessionElements.expected ⟨.established, .negated, .established, .established, .established, .established⟩ = .established ∧
    art296AssemblyProcessionElements.expected ⟨.negated, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art296AssemblyProcessionElements.expected ⟨.established, .negated, .negated, .established, .established, .established⟩ = .negated ∧
    art296AssemblyProcessionElements.expected ⟨.established, .established, .negated, .negated, .established, .established⟩ = .negated ∧
    art296AssemblyProcessionElements.expected ⟨.established, .established, .negated, .established, .negated, .established⟩ = .negated ∧
    art296AssemblyProcessionElements.expected ⟨.established, .established, .negated, .established, .established, .negated⟩ = .negated ∧
    art296AssemblyProcessionElements.expected ⟨.established, .undetermined, .negated, .established, .established, .established⟩ = .undetermined ∧
    art296AssemblyProcessionElements.expected ⟨.undetermined, .established, .negated, .established, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第296条有期徒刑幅度：五年以下 = 6–60 个月（第45条、第99条） -/

@[legal_model] structure AssemblyProcessionFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art296FixedTermBounds :
    LegalModel (AssemblyProcessionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 296 "1"
       "处五年以下有期徒刑、拘役、管制或者剥夺政治权利"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第296条五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第296条“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役、管制、剥夺政治权利不在本模型。"
     scopeNote := "只核第296条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制、剥夺政治权利等主刑与附加刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art296_fixed_term_bounds_iff (f : AssemblyProcessionFixedTermFacts) :
    art296FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art296FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art296_fixed_term_bounds_negated_iff (f : AssemblyProcessionFixedTermFacts) :
    art296FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art296FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art296_fixed_term_bounds_edges :
    art296FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art296FixedTermBounds.expected ⟨6⟩ = .established ∧
    art296FixedTermBounds.expected ⟨60⟩ = .established ∧
    art296FixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art296AssemblyProcessionElements.reading.source.provision.article.base,
        art296AssemblyProcessionElements.reading.source.provision.paragraph),
      (art296FixedTermBounds.reading.source.provision.article.base,
        art296FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(296, "1"), (296, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art296FixedTermBounds.supporting.map (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalAssemblyProcessionDemonstration
