import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国公路法》第七十四、七十五条罚则和第八十二条的权限例外

2017 年 11 月 4 日第五次修正，修改决定自次日施行。仅讨论该版适用的境内公路事项。
https://www.bjhr.gov.cn/zt/xzzfxxgs/ztqzfbm/bjhrcsglw/cgwzfyj/202606/t20260630_4739428.html
https://kjs.mof.gov.cn/gongzuodongtai/201711/t20171106_2744313.htm

先核各罚则的事实，再查可罚上限。两条均由交通主管部门行使相关处罚权和措施。
第九条所禁的非法拦截车辆本身不足以推出擅自设卡、收费。第五十八、五十九、
六十四条的收费条件和设站审批，以及其他规范竞合，须另核。
金额均以分计。上限不决定实际处罚、退赔、没收范围或个人处分。
-/

namespace CnLaw.Semantics.HighwayFine
open CnLaw.Organization

@[legal_source] def art74 : LawSource.SourceText :=
  LawSource.SourceText.inEdition ⟨"cn_05_026", "2017-11-04"⟩ (.ordinary 74) "1"
    "违反法律或者国务院有关规定，擅自在公路上设卡、收费的，由交通主管部门责令停止违法行为，没收违法所得，可以处违法所得三倍以下的罚款，没有违法所得的，可以处二万元以下的罚款；对负有直接责任的主管人员和其他直接责任人员，依法给予行政处分。"

/-- 违法所得和可处罚款的上限均以分计。 -/
@[legal_model] def ceilingFen (gainFen : Nat) : Nat :=
  if gainFen = 0 then 2_000_000 else 3 * gainFen

@[legal_model] def ceilingModel : LegalModel (Nat → Nat) :=
  art74.literalModel "无违法所得时以二万元为上限，有所得时以三倍为上限。"
    "仅用于已确定适用且违法所得已查明的情形。" ceilingFen
    (assumptions := ["以下含本数，零仅指没有违法所得。"])

/-- 与无违法所得相比，上限严格降低的全部情形。 -/
theorem inversion_iff (g : Nat) :
    ceilingFen g < ceilingFen 0 ↔ 1 ≤ g ∧ g ≤ 666_666 := by
  simp [ceilingFen]
  split <;> omega

/-- 分为最小单位时，正所得分支不会恰好等于二万元。 -/
theorem above_zero_ceiling_iff (g : Nat) :
    ceilingFen 0 < ceilingFen g ↔ 666_667 ≤ g := by
  simp [ceilingFen]
  split <;> omega

/-- 两笔违法所得均为正时，上限严格递增。 -/
theorem strict_mono_of_pos (a b : Nat) (ha : 0 < a) (hab : a < b) :
    ceilingFen a < ceilingFen b := by
  simp only [ceilingFen, ite_eq_right (Nat.ne_of_gt ha), ite_eq_right (Nat.ne_of_gt (Nat.lt_trans ha hab))]
  omega

/-- 零点、一分、清单的一元算例和交界两侧。 -/
theorem boundary_witnesses :
    ceilingFen 0 = 2_000_000 ∧ ceilingFen 1 = 3 ∧ ceilingFen 100 = 300 ∧
    ceilingFen 666_666 = 1_999_998 ∧ ceilingFen 666_667 = 2_000_001 := by
  decide

/-- 法律后果的种类、裁量属性和数值参数，不记录已采取的执法动作。 -/
@[legal_model, legal_non_action] inductive Effect74 where
  | transportStop
  | confiscateGain
  | optionalMultiple (factor : Nat)
  | optionalNoGainYuan (yuan : Nat)
  | disciplineDirectSupervisorsAndOthers
  deriving DecidableEq

@[legal_model] def effects74 : LegalModel (List Effect74) :=
  art74.literalModel "责令停止、没收、分档可处罚款和直接责任人员处分。"
    "前四项由交通主管部门处理，两档择一。末项只标示两类直接责任人员，不确定处分机关。"
    [.transportStop, .confiscateGain, .optionalMultiple 3, .optionalNoGainYuan 20000,
     .disciplineDirectSupervisorsAndOthers]
    (assumptions := ["定额参数以元记，计算结果以分计，以下含本数。"])
    (externalFacts := ["本条适用、违法所得核定、退赔及人员责任。"])

@[legal_model] def terms74 : LegalModel.EnumerationMapping effects74 :=
  effects74.mapAtoms [
    ("由交通主管部门责令停止违法行为，", .transportStop),
    ("没收违法所得，", .confiscateGain),
    ("可以处违法所得三倍以下的罚款，", .optionalMultiple 3),
    ("没有违法所得的，可以处二万元以下的罚款；", .optionalNoGainYuan 20000),
    ("对负有直接责任的主管人员和其他直接责任人员，依法给予行政处分", .disciplineDirectSupervisorsAndOthers)]

@[norm_projection] def projection74 : LegalModel.EnumerationProjection effects74 :=
  terms74.statement .penalty "违反法律或者国务院有关规定，擅自在公路上设卡、收费的单位或个人"
    (decode := fun text => do
      guard (text.endsWith "对负有直接责任的主管人员和其他直接责任人员，依法给予行政处分")
      terms74.decodeChain ["由交通主管部门责令停止违法行为，", "没收违法所得，",
      "可以处违法所得三倍以下的罚款，", "没有违法所得的，可以处二万元以下的罚款；"] text)
    (prerequisites := ["违反法律或者国务院有关规定，擅自在公路上设卡、收费"])
    (quantityConstraint := some "违法所得三倍以下；没有违法所得的，二万元以下")
    (variants := [
      ((fun t => t.replace "；对负有直接责任的主管人员和其他直接责任人员，依法给予行政处分" ""), none),
      ((fun t => t.replace "三倍" "五倍"), none),
      ((fun t => t.replace "没有违法所得的，可以处二万元以下的罚款；" ""), none),
      ((fun t => t.replace "交通主管部门" "公路管理机构"), none)])

@[legal_source] def art75 : LawSource.SourceText :=
  art74.atPosition (.ordinary 75) "1"
    "违反本法第二十五条规定，未经有关交通主管部门批准擅自施工的，交通主管部门可以责令停止施工，并可以处五万元以下的罚款。"

@[legal_source] def art82 : LawSource.SourceText :=
  art74.atPosition (.ordinary 82) "1"
    "除本法第七十四条、第七十五条的规定外，本章规定由交通主管部门行使的行政处罚权和行政措施，可以依照本法第八条第四款的规定由公路管理机构行使。"

/-- 两种裁量后果。不能从“并可以”直接推出已实际停工或罚款。 -/
@[legal_model, legal_non_action] inductive Effect75 where
  | discretionaryStop
  | discretionaryFineYuan (yuan : Nat)
  deriving DecidableEq

@[legal_model] def effects75 : LegalModel (List Effect75) :=
  art75.literalModel "交通主管部门可以责令停止施工，并可以处五万元以下罚款。"
    "限定于违反第二十五条、未经有关交通主管部门批准擅自施工。"
    [.discretionaryStop, .discretionaryFineYuan 50000]

@[legal_model] def terms75 : LegalModel.EnumerationMapping effects75 :=
  effects75.mapAtoms [("交通主管部门可以责令停止施工，", .discretionaryStop),
    ("并可以处五万元以下的罚款", .discretionaryFineYuan 50000)]

@[norm_projection] def projection75 : LegalModel.EnumerationProjection effects75 :=
  terms75.statement .penalty "违反本法第二十五条规定，未经有关交通主管部门批准擅自施工的单位或个人"
    (decode := fun text => do
      guard (text.endsWith "并可以处五万元以下的罚款")
      terms75.decodeChain ["交通主管部门可以责令停止施工，"] text)
    (prerequisites := ["违反本法第二十五条规定，未经有关交通主管部门批准擅自施工"])
    (quantityConstraint := some "五万元以下")
    (variants := [((fun t => t.replace "可以责令" "责令"), none),
      ((fun t => t.replace "五万元" "二万元"), none)])

/-- 处罚对象的限定要件。抽取附加的“单位或个人”不另作法定主体列举。 -/
@[legal_model, legal_non_action] inductive Ground where
  | breachLawOrStateCouncilRule
  | unauthorizedHighwayCheckpointCharging
  | breachArticle25
  | buildWithoutTransportApproval
  deriving DecidableEq

@[legal_model] def requirements74 : LegalModel (List Ground) :=
  art74.literalModel "违反法律或者国务院有关规定，且擅自在公路上设卡、收费。"
    "两项共同限定处罚对象，须就同一事项分别查明。" [.breachLawOrStateCouncilRule, .unauthorizedHighwayCheckpointCharging]

@[legal_model] def requirementTerms74 : LegalModel.EnumerationMapping requirements74 :=
  requirements74.mapAtoms [("违反法律或者国务院有关规定，", .breachLawOrStateCouncilRule),
    ("擅自在公路上设卡、收费的", .unauthorizedHighwayCheckpointCharging)]

@[norm_projection] def subject74 : LegalModel.EnumerationProjection requirements74 :=
  requirementTerms74.subject .penalty
    "由交通主管部门责令停止违法行为，没收违法所得，可以处违法所得三倍以下的罚款，没有违法所得的，可以处二万元以下的罚款；对负有直接责任的主管人员和其他直接责任人员，依法给予行政处分"
    (decode := fun text => do
      let who ← text.dropSuffix? "单位或个人"
      requirementTerms74.decodeChain ["违反法律或者国务院有关规定，"] who.toString)
    (prerequisites := projection74.prerequisites)
    (quantityConstraint := projection74.quantityConstraint)
    (variants := [((fun t => t.replace "国务院" ""), none),
      ((fun t => t.replace "收费" ""), none)])

@[legal_model] def requirements75 : LegalModel (List Ground) :=
  art75.literalModel "违反本法第二十五条规定，且未经有关交通主管部门批准擅自施工。"
    "两项共同限定处罚对象，须就同一事项分别查明。" [.breachArticle25, .buildWithoutTransportApproval]

@[legal_model] def requirementTerms75 : LegalModel.EnumerationMapping requirements75 :=
  requirements75.mapAtoms [("违反本法第二十五条规定，", .breachArticle25),
    ("未经有关交通主管部门批准擅自施工的", .buildWithoutTransportApproval)]

@[norm_projection] def subject75 : LegalModel.EnumerationProjection requirements75 :=
  requirementTerms75.subject .penalty
    "交通主管部门可以责令停止施工，并可以处五万元以下的罚款"
    (decode := fun text => do
      let who ← text.dropSuffix? "单位或个人"
      requirementTerms75.decodeChain ["违反本法第二十五条规定，"] who.toString)
    (prerequisites := projection75.prerequisites)
    (quantityConstraint := projection75.quantityConstraint)
    (variants := [((fun t => t.replace "第二十五条" ""), none),
      ((fun t => t.replace "未经" ""), none)])

/-- 输入按同一事项核实，第二项整体认定，保留设卡与收费关系的解释空间。 -/
@[legal_model] def grounds74 : LegalModel (FactStatus → FactStatus → FactStatus) :=
  art74.literalModel "违反法律或者国务院有关规定，且擅自在公路上设卡、收费。"
    "核对明文要件，不处理规范竞合。未知所得不影响行为要件。" FactStatus.and
    (externalFacts := ["违反法律或者国务院有关规定", "擅自在公路上设卡、收费"])

@[legal_model] def grounds75 : LegalModel (FactStatus → FactStatus → FactStatus) :=
  art75.literalModel "违反第二十五条，且未经有关交通主管部门批准擅自施工。"
    "仅报请或程序有瑕疵均不能替代未经批准擅自施工的认定。" FactStatus.and
    (externalFacts := ["违反第二十五条的报批规定", "未经有关交通主管部门批准擅自施工"])

/-- 两组事实分别代入。任一否定即排除，只有尚无否定时缺证才保留未定。 -/
theorem grounds_status (a b : FactStatus) :
    let result := if a = .negated ∨ b = .negated then FactStatus.negated
      else if a = .established ∧ b = .established then .established else .undetermined
    grounds74.expected a b = result ∧ grounds75.expected a b = result := by
  cases a <;> cases b <;> decide

/-- 从事项解码取参数。未取得上限时须另查要件状态、金额及文本。 -/
@[legal_model] def projected74 :
    LegalModel (String → FactStatus → FactStatus → Option Nat → Option Nat) :=
  art74.literalModel "两项要件均成立才按已核定所得选择可罚上限。"
    "仅作本条内部计算，输入为经主体、条件、数量及引文核验的事项。"
    (fun text breach conduct gain =>
      match grounds74.expected breach conduct, projection74.decode text, gain with
      | .established, some [.transportStop, .confiscateGain, .optionalMultiple k,
          .optionalNoGainYuan y, .disciplineDirectSupervisorsAndOthers], some g =>
        some (if g = 0 then y * 100 else k * g)
      | _, _, _ => none)

@[legal_model] def projected75 : LegalModel (String → FactStatus → FactStatus → Option Nat) :=
  art75.literalModel "两项要件均成立才取可处罚款上限，以下含本数。"
    "输入为经核验的事项，金额以分计。裁量及具体管辖另核。"
    (fun text breach building =>
      match grounds75.expected breach building, projection75.decode text with
      | .established, some [.discretionaryStop, .discretionaryFineYuan y] => some (y * 100)
      | _, _ => none)

theorem projected74_eq (t : String) (a b : FactStatus) (g : Option Nat)
    (h : projection74.decode t = some effects74.expected) :
    projected74.expected t a b g =
      if a = .established ∧ b = .established then g.map ceilingFen else none := by
  simp only [projected74, LawSource.SourceText.literalModel, LegalModel.literal, h]
  cases a <;> cases b <;> cases g <;> rfl

theorem projected75_eq (t : String) (a b : FactStatus)
    (h : projection75.decode t = some effects75.expected) :
    projected75.expected t a b =
      if a = .established ∧ b = .established then some 5000000 else none := by
  simp only [projected75, LawSource.SourceText.literalModel, LegalModel.literal, h]
  cases a <;> cases b <;> rfl

theorem failed_decode (t : String) (a b : FactStatus) (g : Option Nat) :
    (projection74.decode t = none → projected74.expected t a b g = none) ∧
    (projection75.decode t = none → projected75.expected t a b = none) := by
  constructor <;> intro h
  · simp only [projected74, LawSource.SourceText.literalModel, LegalModel.literal, h]
    cases grounds74.expected a b <;> rfl
  · simp only [projected75, LawSource.SourceText.literalModel, LegalModel.literal, h]
    cases grounds75.expected a b <;> rfl

/-- 第八十二条只限本章规定由交通主管部门行使的处罚权和行政措施。 -/
@[legal_model] def exclusions82 : LegalModel (List Nat) :=
  art82.literalModel "第七十四、七十五条同时排除在本条授权路径之外。"
    "只列法条号，不排除另有依据的职权。" [74, 75]

@[legal_model] def excludedTerms : LegalModel.EnumerationMapping exclusions82 :=
  exclusions82.mapAtoms [("第七十四条", 74), ("第七十五条", 75)]

/-- 明列的职权客体。 -/
@[legal_model, legal_non_action] inductive Power82 where
  | penaltyPower
  | administrativeMeasure
  deriving DecidableEq

@[legal_model] def powers82 : LegalModel (List Power82) :=
  art82.literalModel "行政处罚权与行政措施均受例外限制。"
    "仅核公路管理机构依第八条第四款决定行使的路径。" [.penaltyPower, .administrativeMeasure]

@[legal_model] def terms82 : LegalModel.EnumerationMapping powers82 :=
  powers82.mapAtoms [("行政处罚权", .penaltyPower), ("行政措施", .administrativeMeasure)]

/-- 抽取记录将第八条第四款置前，scope 字段记录职权范围，无地域推断。 -/
@[norm_projection] def projection82 : LegalModel.EnumerationProjection powers82 :=
  terms82.statement .authority "公路管理机构"
    (decode := fun text => do
      let rest ← text.dropPrefix? "依照本法第八条第四款的规定行使本章规定由交通主管部门行使的"
      terms82.decodeSplit "和" "" "" rest.toString)
    (prerequisites := ["除本法第七十四条、第七十五条的规定外"])
    (exceptions := ["本法第七十四条、第七十五条规定的情形"])
    (territorialScope := some "本章规定由交通主管部门行使的行政处罚权和行政措施")
    (wrongStatements := ["依照本法第八条第四款的规定行使本章规定由交通主管部门行使的行政措施"])

/-- 第八十二条路径的例外、限定客体与授权依据。两类职权各自适用同一限制。 -/
@[legal_model, legal_non_action] inductive RouteElement where
  | exceptArticle (number : Nat)
  | inChapterTransportScope (power : Power82)
  | agencyMayExerciseUnderArticle8Para4
  deriving DecidableEq

@[legal_model] def routeElements : LegalModel (List RouteElement) :=
  art82.literalModel "排除两条后，公路管理机构可依第八条第四款行使本章规定的两类交通主管部门职权。"
    "授权不等于已有适用决定。例外优先于职权范围和决定的核实。"
    (exclusions82.expected.map RouteElement.exceptArticle ++
      powers82.expected.map RouteElement.inChapterTransportScope ++ [.agencyMayExerciseUnderArticle8Para4])

@[legal_model] def routeTerms : LegalModel.EnumerationMapping routeElements :=
  routeElements.mapEntries [
    ("除本法第七十四条、第七十五条的规定外", [.exceptArticle 74, .exceptArticle 75]),
    ("本章规定由交通主管部门行使的行政处罚权和行政措施",
      [.inChapterTransportScope .penaltyPower, .inChapterTransportScope .administrativeMeasure]),
    ("可以依照本法第八条第四款的规定由公路管理机构行使", [.agencyMayExerciseUnderArticle8Para4])]

/-- 仅在整条记录对照中解释。固定字段与原投影共用，Adapter 另核主体、权力类别、
条件、例外、范围与完整引句。“可以”对应授权类别，事项字段本身没有这个词。 -/
@[norm_projection] def routeProjection : LegalModel.EnumerationProjection routeElements :=
  routeTerms.statement projection82.relation projection82.actor
    (decode := fun text => do
      let [condition] := projection82.prerequisites | none
      let excluded ← routeTerms.decode condition
      let [basis, scope] := text.splitOn "行使本章" | none
      let objects ← routeTerms.decode ("本章" ++ scope)
      let .authority := projection82.relation | none
      let authority ← routeTerms.decode ("可以" ++ basis ++ "由" ++ projection82.actor ++ "行使")
      return excluded ++ objects ++ authority)
    (prerequisites := projection82.prerequisites)
    (exceptions := projection82.exceptions)
    (territorialScope := projection82.territorialScope)
    (wrongActors := ["交通主管部门"])
    (variants := [((fun t => t.replace "第四款" "第三款"), none),
      ((fun t => t.replace "本章" "本法"), none),
      ((fun t => t.replace "和" "或"), none)])

@[legal_model] def agencyRoute : LegalModel (Nat → FactStatus → FactStatus → FactStatus) :=
  art82.literalModel "先排除两条，再核职权范围及第八条第四款的决定。"
    "仅评价本条路径。县级以上地方人民政府交通主管部门可以决定，未核决定保留未定。"
    (fun article withinScope designated =>
      if article ∈ exclusions82.expected then .negated else withinScope.and designated)
    (externalFacts := ["职权确属本章该条规定由交通主管部门行使的处罚权或行政措施",
      "已有适用于该事项和公路管理机构的合法决定"])

theorem agency_route_eq (n : Nat) (s d : FactStatus) :
    agencyRoute.expected n s d =
      if n = 74 ∨ n = 75 ∨ s = .negated ∨ d = .negated then .negated
      else if s = .established ∧ d = .established then .established else .undetermined := by
  change (if n ∈ [74, 75] then FactStatus.negated else s.and d) = _
  by_cases h : n = 74 ∨ n = 75
  · rcases h with rfl | rfl <;> simp
  · simp only [not_or] at h
    cases s <;> cases d <;> simp [h.1, h.2, FactStatus.and]

end CnLaw.Semantics.HighwayFine
