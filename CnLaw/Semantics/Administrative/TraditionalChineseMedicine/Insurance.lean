import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国中医药法》第49、53条　医保纳入与部门失职
2016-12-25 通过，2017-07-01 施行。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_6955e10a898d449b8b8adb3b0f25f25d.html
每次审查同一部门。逐件核实应纳入何范围，再汇总已到履行节点的遗漏。
-/

namespace CnLaw.Semantics.TCM.Insurance
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive ObjectKind where
  | institution | service | slices | patentMedicine | hospitalPreparation
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Scope where
  | designated | payable
  deriving DecidableEq, Repr

@[legal_model] def routes : LegalModel (List (ObjectKind × Scope)) :=
  LegalModel.literal (.inEdition ⟨"cn_04_063", "2016-12-25"⟩ 49 "1"
    "县级以上地方人民政府有关部门应当按照国家规定，将符合条件的中医医疗机构纳入基本医疗保险定点医疗机构范围，将符合条件的中医诊疗项目、中药饮片、中成药和医疗机构中药制剂纳入基本医疗保险基金支付范围。")
    "按对象分别核对国家规定条件和对应范围，县级在内。"
    "只问本条纳入义务，不推定个案报销或其他对象不能依别的规定纳入。"
    [(.institution, .designated), (.service, .payable), (.slices, .payable),
     (.patentMedicine, .payable), (.hospitalPreparation, .payable)]
    (externalFacts := ["部门层级及职责归属、对象类别、按国家规定是否符合条件、相应范围的履行情况。"])

@[legal_model] def routeTerms := routes.mapEntries
  [("县级以上地方人民政府有关部门应当按照国家规定，将符合条件的中医医疗机构纳入基本医疗保险定点医疗机构范围，",
    [(.institution, .designated)]),
   ("将符合条件的中医诊疗项目、中药饮片、中成药和医疗机构中药制剂纳入基本医疗保险基金支付范围。",
    [(.service, .payable), (.slices, .payable), (.patentMedicine, .payable),
     (.hospitalPreparation, .payable)])]

@[norm_projection] def inclusionProjection :=
  routeTerms.statement .duty "县级以上地方人民政府有关部门"
    (decode := routeTerms.decodeWrappedParts "，"
      [("县级以上地方人民政府有关部门应当按照国家规定，", "，"), ("", "。")])
    (prerequisites := ["按照国家规定", "中医医疗机构符合条件", "中医诊疗项目、中药饮片、中成药和医疗机构中药制剂符合条件"])
    (variants := [(fun _ => "将符合条件的中医医疗机构纳入基本医疗保险定点医疗机构范围，将符合条件的中医诊疗项目、中药饮片、中成药和医疗机构中药制剂纳入基本医疗保险定点医疗机构范围", none)])

/-- 层级相对于县级界线。未知层级另列，不从未知推出地方性。 -/
@[legal_model, legal_non_action] inductive Tier where
  | lower | county | higherLocal | central | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "县级以下是两条主体范围外的对照层级"] Tier.lower
attribute [legal_auxiliary "部门层级证据不足，不能据此判定是否达到县级"] Tier.unknown

@[legal_model] def localTiers : LegalModel (List Tier) :=
  routes.withExpected [.county, .higherLocal]
    (conclusion := "第49条要求地方政府有关部门，县级在内，中央层级不在此列。")

@[legal_model] def localTierTerms := localTiers.mapSingleExplicit
  "县级以上地方人民政府有关部门" [.county, .higherLocal]

/-- 同一件对象的资格和该部门对它的职权分别取证。履行按范围分别查，未届期等
尚不能判断履行与否时保留未定。 -/
@[legal_model] structure CaseFile where
  kind : ObjectKind
  competent : FactStatus
  eligible : FactStatus
  performed : Scope → FactStatus

@[legal_model] def inclusion : LegalModel (Tier → CaseFile → Scope → FactStatus) :=
  routes.withExpected fun t f s =>
    if (f.kind, s) ∈ routes.expected then
      let localLevel : FactStatus :=
        if t = .unknown then .undetermined
        else if t ∈ localTiers.expected then .established else .negated
      localLevel.and (f.competent.and f.eligible)
    else .negated

theorem destination (k : ObjectKind) (s : Scope) :
    (k, s) ∈ routes.expected ↔
      (k = .institution ∧ s = .designated) ∨ (k ≠ .institution ∧ s = .payable) := by
  cases k <;> cases s <;> decide

theorem inclusion_yes (t : Tier) (f : CaseFile) (s : Scope) :
    inclusion.expected t f s = .established ↔
      (f.kind, s) ∈ routes.expected ∧ (t = .county ∨ t = .higherLocal) ∧
      f.competent = .established ∧ f.eligible = .established := by
  by_cases h : (f.kind, s) ∈ routes.expected <;> cases t <;>
    simp [inclusion, localTiers, LegalModel.withExpected, h, FactStatus.and_eq_established_iff]

theorem inclusion_no (t : Tier) (f : CaseFile) (s : Scope) :
    inclusion.expected t f s = .negated ↔
      (f.kind, s) ∉ routes.expected ∨ t = .lower ∨ t = .central ∨
      f.competent = .negated ∨ f.eligible = .negated := by
  by_cases h : (f.kind, s) ∈ routes.expected <;> cases t <;>
    simp [inclusion, localTiers, LegalModel.withExpected, h, FactStatus.and_eq_negated_iff]

/-- 只要一件在对应范围确有应履行而未履行，就有本批失职依据。 -/
@[legal_model] def omissions : LegalModel (Tier → List CaseFile → FactStatus) :=
  routes.withExpected (fun t files => FactStatus.any (files.map fun f =>
    ((inclusion.expected t f .designated).and (f.performed .designated).not).or
      ((inclusion.expected t f .payable).and (f.performed .payable).not)))
    (conclusion := "对定点与支付范围分查未履行，空批次不提供失职依据。")

theorem omission_yes (t : Tier) (files : List CaseFile) :
    omissions.expected t files = .established ↔
      ∃ f ∈ files, ∃ s, inclusion.expected t f s = .established ∧
        f.performed s = .negated := by
  have splitScope (p : Scope → Prop) : (∃ s, p s) ↔ p .designated ∨ p .payable := by
    constructor
    · rintro ⟨s,h⟩
      cases s
      · exact .inl h
      · exact .inr h
    · rintro (h|h)
      · exact ⟨_,h⟩
      · exact ⟨_,h⟩
  simp [omissions, LegalModel.withExpected, FactStatus.any_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, splitScope]

theorem omission_no (t : Tier) (files : List CaseFile) :
    omissions.expected t files = .negated ↔
      ∀ f ∈ files, ∀ s, inclusion.expected t f s = .negated ∨
        f.performed s = .established := by
  have splitScope (p : Scope → Prop) : (∀ s, p s) ↔ p .designated ∧ p .payable := by
    exact ⟨fun h => ⟨h _, h _⟩, fun h s => by cases s <;> first | exact h.1 | exact h.2⟩
  simp [omissions, LegalModel.withExpected, FactStatus.any_eq_negated_iff,
    FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, splitScope]

/-- 分查责令改正机关和依法处分对象。每组末项表示已确认在该组法定范围外。 -/
@[legal_model, legal_non_action] inductive Role where
  | ownGovernment | superiorDepartment | otherAuthority
  | directSupervisor | otherDirectPerson | otherPerson
  deriving DecidableEq, Repr

attribute [legal_auxiliary "不属于第53条两类责令改正机关的对照身份"] Role.otherAuthority
attribute [legal_auxiliary "已排除两类直接责任身份的对照人员，区别于身份待核"] Role.otherPerson

@[legal_model] def roles : LegalModel (List Role) :=
  LegalModel.literal (.inEdition ⟨"cn_04_063", "2016-12-25"⟩ 53 "1"
    "县级以上人民政府中医药主管部门及其他有关部门未履行本法规定的职责的，由本级人民政府或者上级人民政府有关部门责令改正；情节严重的，对直接负责的主管人员和其他直接责任人员，依法给予处分。")
    "任一列明机关可作为责令改正机关。情节严重时另对两类直接责任人员逐人核实处分依据。"
    "被查对象为中医药主管部门或其他有关部门。只判断本条依据，不选定具体机关或处分种类。"
    [.ownGovernment, .superiorDepartment, .directSupervisor, .otherDirectPerson]
    (supporting := [routes.asRelatedSupport "医保纳入是本法职责之一。"])
    (externalFacts := ["同一部门层级、其余本法职责是否未履行、相关失职情节是否严重、机关或人员的身份归属。"])

@[legal_model] def roleTerms := roles.mapSingleExplicit
  "县级以上人民政府中医药主管部门及其他有关部门未履行本法规定的职责的，由本级人民政府或者上级人民政府有关部门责令改正；情节严重的，对直接负责的主管人员和其他直接责任人员，依法给予处分。"
  [.ownGovernment, .superiorDepartment, .directSupervisor, .otherDirectPerson]

@[norm_projection] def responsibilityProjection :=
  roleTerms.statement .penalty "县级以上人民政府中医药主管部门及其他有关部门"
    (decode := roleTerms.decodeExact
      "由本级人民政府或者上级人民政府有关部门责令改正；情节严重的，对直接负责的主管人员和其他直接责任人员依法给予处分"
      "县级以上人民政府中医药主管部门及其他有关部门未履行本法规定的职责的，由本级人民政府或者上级人民政府有关部门责令改正；情节严重的，对直接负责的主管人员和其他直接责任人员，依法给予处分。")
    (prerequisites := ["未履行本法规定的职责"])
    (variants := [(fun _ => "由本级人民政府和上级人民政府有关部门责令改正；情节严重的，对直接负责的主管人员和其他直接责任人员依法给予处分", none)])

@[legal_model] def departmentTiers : LegalModel (List Tier) :=
  roles.withExpected [.county, .higherLocal, .central]
    (conclusion := "第53条主体按县级以上理解，未沿用第49条的地方限定。")

@[legal_model] def departmentTierTerms := departmentTiers.mapSingleExplicit
  "县级以上人民政府中医药主管部门及其他有关部门" [.county, .higherLocal, .central]

/-- otherFailure 包括未列入本批的本法职责，不能从一个空批次推定全面履职。 -/
@[legal_model] def failure :
    LegalModel (Tier → List CaseFile → FactStatus → FactStatus) :=
  roles.withExpected (fun t files otherFailure =>
    let level : FactStatus :=
      if t = .unknown then .undetermined
      else if t ∈ departmentTiers.expected then .established else .negated
    level.and ((omissions.expected t files).or otherFailure))
    (conclusion := "县级以上有关部门未履行任一本法职责即有责令改正依据。")

theorem failure_yes (t : Tier) (fs : List CaseFile) (o : FactStatus) :
    failure.expected t fs o = .established ↔
      (t = .county ∨ t = .higherLocal ∨ t = .central) ∧
      (omissions.expected t fs = .established ∨ o = .established) := by
  cases t <;> simp [failure, departmentTiers, LegalModel.withExpected, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff]

theorem failure_no (t : Tier) (fs : List CaseFile) (o : FactStatus) :
    failure.expected t fs o = .negated ↔ t = .lower ∨
      (omissions.expected t fs = .negated ∧ o = .negated) := by
  cases t <;> simp [failure, departmentTiers, LegalModel.withExpected, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff]

/-- 对一个候选身份查改正机关或处分对象依据。身份待核时传入该身份的证据状态。
严重程度与直接责任均限于所审失职。 -/
@[legal_model] def basis :
    LegalModel (Tier → List CaseFile → FactStatus → FactStatus → Role → FactStatus → FactStatus) :=
  roles.withExpected fun t fs other serious r identity =>
    if r ∈ roles.expected then
      let base := (failure.expected t fs other).and identity
      match r with
      | .ownGovernment | .superiorDepartment => base
      | _ => base.and serious
    else .negated

theorem basis_yes (t : Tier) (fs : List CaseFile) (o g i : FactStatus) (r : Role) :
    basis.expected t fs o g r i = .established ↔
      failure.expected t fs o = .established ∧ i = .established ∧
      (r = .ownGovernment ∨ r = .superiorDepartment ∨
       ((r = .directSupervisor ∨ r = .otherDirectPerson) ∧ g = .established)) := by
  cases r <;> simp [basis, LegalModel.withExpected, roles, LegalModel.literal,
    FactStatus.and_eq_established_iff, and_assoc]

theorem basis_no (t : Tier) (fs : List CaseFile) (o g i : FactStatus) (r : Role) :
    basis.expected t fs o g r i = .negated ↔
      failure.expected t fs o = .negated ∨ i = .negated ∨
      r = .otherAuthority ∨ r = .otherPerson ∨
      ((r = .directSupervisor ∨ r = .otherDirectPerson) ∧ g = .negated) := by
  cases r <;> simp [basis, LegalModel.withExpected, roles, LegalModel.literal,
    FactStatus.and_eq_negated_iff, or_assoc]

/-- 县级部门漏纳入符合条件的饮片。其他案卷、其他职责均不能覆盖这一遗漏。 -/
theorem slices_omitted (fs : List CaseFile) (o g : FactStatus) :
    let batch := (⟨.slices, .established, .established, fun _ => .negated⟩ : CaseFile) :: fs
    basis.expected .county batch o g .superiorDepartment .established = .established ∧
    basis.expected .county batch o g .directSupervisor .established = g := by
  cases g <;> exact ⟨rfl, rfl⟩

example : omissions.expected .county
    [⟨.institution, .established, .undetermined, fun _ => .negated⟩,
     ⟨.service, .established, .established, fun _ => .established⟩] = .undetermined := by decide

example : omissions.expected .county
    [⟨.institution, .established, .established, fun _ => .established⟩,
     ⟨.hospitalPreparation, .established, .established,
        fun s => if s = .designated then .established else .negated⟩] = .established := by decide

-- 职责未履行已经查明，层级待核仍不能确认改正依据。范围外机关则可直接排除。
example : basis.expected .unknown [] .established .negated
    .ownGovernment .established = .undetermined ∧
    basis.expected .county [] .established .established
    .otherAuthority .established = .negated := by decide

example : basis.expected .central [] .established .established
    .otherDirectPerson .established = .established ∧
    basis.expected .central [] .established .established
    .otherPerson .established = .negated := by decide

example : basis.expected .county [] .established .undetermined
    .ownGovernment .established = .established ∧
    basis.expected .county [] .established .undetermined
    .directSupervisor .established = .undetermined := by decide

/-- 定点落实不代替制剂纳入。县级部门对同一制剂的资格证据如何，决定本批结论。 -/
theorem designation_alone (q : FactStatus) :
    let fs : List CaseFile :=
      [⟨.institution, .established, .established, fun _ => .established⟩,
       ⟨.hospitalPreparation, .established, q, fun _ => .negated⟩]
    omissions.expected .county fs = q ∧
    omissions.expected .lower fs = .negated ∧
    omissions.expected .central fs = .negated := by
  cases q <;> exact ⟨rfl, rfl, rfl⟩

end CnLaw.Semantics.TCM.Insurance
