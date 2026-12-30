import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国英雄烈士保护法》第5、6条　纪念活动与遗属代表邀请

2018-04-27 通过，2018-05-01 施行。对已选定适用版别的一次活动逐项核实。
同一主体可有多个身份。日期、身份或活动事实有争议时保留未定。
-/

namespace CnLaw.Semantics.HeroesMartyrs.Commemorations
open CnLaw CnLaw.LegalModel CnLaw.Organization CnLaw.TimePeriod

/-- 第5条第1款，日期按公历月、日配对，不作工作日顺延。 -/
@[legal_model] def annual : LegalModel (List (Nat × Nat)) :=
  LegalModel.literal (.inEdition ⟨"cn_02_045", "2018-04-27"⟩ 5 "1"
    "每年9月30日为烈士纪念日，国家在首都北京天安门广场人民英雄纪念碑前举行纪念仪式，缅怀英雄烈士。")
    "每年同一月日举行国家纪念仪式。" "国家仪式的地点限定不移用于地方活动。" [(9, 30)]

@[legal_model] def annualTerms : EnumerationMapping annual :=
  annual.mapAtoms [("每年9月30日为烈士纪念日，国家在首都北京天安门广场人民英雄纪念碑前举行纪念仪式，缅怀英雄烈士", (9, 30))]

@[norm_projection] def annualProjection : EnumerationProjection annual :=
  annualTerms.statement .procedure "国家"
    (decode := annualTerms.decodeWrapped "每年9月30日为烈士纪念日，国家" "")
    (proceduralTiming := some "每年9月30日")
    (wrongActors := ["地方人民政府"])
    (variants := [(fun s => s.replace "人民英雄纪念碑前" "", none),
                  (fun s => s.replace "，缅怀英雄烈士" "", none)])

@[legal_model] def memorialDay : LegalModel (Option Ymd → FactStatus) :=
  LegalModel.literal annual.reading.source "只有有效日期的月日命中才确认烈士纪念日。"
    "日期缺失或历法无效待核。版别适用另核。"
    (fun date => match date with
      | none => .undetermined
      | some d => if d.valid then .ofBool (annual.expected.contains (d.month, d.day))
                  else .undetermined)

/-- 当日国家仪式是否存在缺项。ceremony 指国家举行缅怀英雄烈士的纪念仪式。 -/
@[legal_model] def stateGap : LegalModel (Option Ymd → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal annual.reading.source "国家仪式与法定地点缺一即有缺项。"
    "只查第5条首款国家仪式，不评价其他场地能否另办活动。"
    (fun date ceremony atMonument => (memorialDay.expected date).and (ceremony.and atMonument).not)
    (externalFacts := ["国家是否举行该仪式", "是否在首都北京天安门广场人民英雄纪念碑前"])

/-- 两条各自的主体资格，允许同一主体分别满足多项。 -/
@[legal_model, legal_non_action] inductive Capacity where
  | countyOrHigherLocalGovernment | militaryDepartment
  | organ | group | village | community | school | enterpriseOrInstitution | militaryUnit
  deriving DecidableEq, Repr

@[legal_model] def mandatory : LegalModel (List Capacity) :=
  LegalModel.literal (.inEdition ⟨"cn_02_045", "2018-04-27"⟩ 5 "2"
    "县级以上地方人民政府、军队有关部门应当在烈士纪念日举行纪念活动。")
    "两类主体分别负有当日举行义务。" "县级计入，军队有关部门不套地方层级。"
    [.countyOrHigherLocalGovernment, .militaryDepartment]

@[legal_model] def mandatoryTerms : EnumerationMapping mandatory :=
  mandatory.mapAtoms [("县级以上地方人民政府", .countyOrHigherLocalGovernment),
    ("军队有关部门应当在烈士纪念日举行纪念活动", .militaryDepartment)]

@[norm_projection] def mandatoryProjection : EnumerationProjection mandatory :=
  mandatoryTerms.subject .duty "在烈士纪念日举行纪念活动"
    (decode := mandatoryTerms.decodeSplit "、" "" "应当在烈士纪念日举行纪念活动")
    (proceduralTiming := some "烈士纪念日")
    (wrongStatements := ["举行纪念活动"])
    (variants := [(fun s => s.replace "县级以上" "县级以下", none),
                  (fun s => s.replace "部门" "单位", none)])

/-- 已知为地方人民政府时，输入其层级与县级的比较结果。 -/
@[legal_model] def localGrade : LegalModel (Option Ordering → FactStatus) :=
  LegalModel.literal mandatory.reading.source "与县级同级或更高均计入。"
    "仅用于核定地方人民政府的层级，未查明层级不作排除。"
    (fun rank => match rank with
      | none => .undetermined
      | some r => .ofBool (r != .lt))

@[legal_model] def mustHold : LegalModel (Option Ymd → (Capacity → FactStatus) → FactStatus) :=
  LegalModel.literal mandatory.reading.source "烈士纪念日与任一法定身份同时满足即应举行。"
    "其他单位身份不抵消本款义务。"
    (fun date roles => (memorialDay.expected date).and (.any (mandatory.expected.map roles)))
    (supporting := [.related annual.reading.source "首款明确烈士纪念日。"])
    (externalFacts := ["日期及各项身份，地方政府按与县级比较的结果核定"])

/-- 第5条第3款只明列邀请对象，未规定到场率。 -/
@[legal_model, legal_non_action] inductive Invitee where
  | survivorRepresentative
  deriving DecidableEq, Repr

@[legal_model] def guests : LegalModel (List Invitee) :=
  LegalModel.literal (.inEdition ⟨"cn_02_045", "2018-04-27"⟩ 5 "3"
    "举行英雄烈士纪念活动，邀请英雄烈士遗属代表参加。")
    "核对遗属代表是否受邀。" "不推定邀请人数或实际出席。" [.survivorRepresentative]

@[legal_model] def guestTerms : EnumerationMapping guests :=
  guests.mapAtoms [("举行英雄烈士纪念活动，邀请英雄烈士遗属代表参加", .survivorRepresentative)]

@[norm_projection] def guestProjection : EnumerationProjection guests :=
  guestTerms.statement .procedure "举行英雄烈士纪念活动的主办方"
    (decode := guestTerms.decodeWrapped "举行英雄烈士纪念活动，" "")
    (wrongActors := ["英雄烈士遗属代表"])
    (variants := [(fun s => s.replace "代表" "", none),
                  (fun s => s.replace "邀请" "要求", none)])

@[legal_model] def contextual : LegalModel (List Capacity) :=
  LegalModel.literal (.inEdition ⟨"cn_02_045", "2018-04-27"⟩ 6 "1"
    "在清明节和重要纪念日，机关、团体、乡村、社区、学校、企业事业单位和军队有关单位根据实际情况，组织开展英雄烈士纪念活动。")
    "清明节或重要纪念日，明列主体根据实际情况组织开展。"
    "不从主体与日期直接推出一律举行或一律可免。"
    [.organ, .group, .village, .community, .school, .enterpriseOrInstitution, .militaryUnit]

@[legal_model] def contextualTerms : EnumerationMapping contextual :=
  contextual.mapAtoms [("在清明节和重要纪念日，机关", .organ), ("团体", .group), ("乡村", .village),
    ("社区", .community), ("学校", .school), ("企业事业单位", .enterpriseOrInstitution),
    ("和军队有关单位根据实际情况，组织开展英雄烈士纪念活动", .militaryUnit)]

@[norm_projection] def contextualProjection : EnumerationProjection contextual :=
  contextualTerms.subject .permission "组织开展英雄烈士纪念活动"
    (decode := fun text => do
      let [front, last] := text.splitOn "和" | none
      let bodies ← contextualTerms.decodeSplit "、" "在清明节和重要纪念日，" "" front
      let unit ← contextualTerms.decodeWrapped "和" "根据实际情况，组织开展英雄烈士纪念活动" last
      return bodies ++ unit)
    (prerequisites := ["根据实际情况"])
    (proceduralTiming := some "清明节和重要纪念日")
    (wrongStatements := ["开展纪念活动"])
    (variants := [(fun s => s.replace "军队有关单位" "军队有关部门", none),
                  (fun s => s.replace "企业事业单位" "企业", none)])

@[legal_model] def assess : LegalModel (FactStatus → FactStatus → (Capacity → FactStatus) → FactStatus) :=
  LegalModel.literal contextual.reading.source "任一时点与任一身份相交即进入结合实际安排的范围。"
    "输出范围，不代定安排。清明节与重要纪念日分别核实。"
    (fun qingming important roles =>
      (qingming.or important).and (.any (contextual.expected.map roles)))
    (externalFacts := ["清明节", "重要纪念日", "各项主体资格"])

/-- 核实实际举行后，主办方有无漏邀。未办时本项不触发，不免除应办而未办的责任判断。 -/
@[legal_model] def invitationGap : LegalModel (FactStatus → (Invitee → FactStatus) → FactStatus) :=
  LegalModel.literal guests.reading.source "依活动性质核邀请，实际举行而未邀请才确认漏邀。"
    "按第三款未重述日期的文义，包含第6条场合实际举行的活动。"
    (fun held invited => held.and (FactStatus.all (guests.expected.map invited)).not)
    (supporting := [.related contextual.reading.source "第6条同称英雄烈士纪念活动。"])
    (externalFacts := ["是否实际举行英雄烈士纪念活动", "是否邀请遗属代表参加"])

/-- 对照读法，若随前款限于烈士纪念日，另加日期条件。仅供比较。 -/
@[legal_model] def dayOnlyGap :
    LegalModel (Option Ymd → FactStatus → (Invitee → FactStatus) → FactStatus) :=
  LegalModel.literal guests.reading.source "按上下文限于当日的假设，非当日不会在本款标出漏邀。"
    "仅测试日期限制的影响，不据此免除邀请。"
    (fun date held invited => (memorialDay.expected date).and (invitationGap.expected held invited))
    (methods := [.systematic])
    (supporting := [.related mandatory.reading.source "前款限定烈士纪念日。"])

/-- 任意年份检验，月、日必须同时相等。 -/
theorem annual_iff (d : Ymd) :
    memorialDay.expected (some d) = .established ↔
      d.valid = true ∧ d.month = 9 ∧ d.day = 30 := by
  change (if d.valid then FactStatus.ofBool ([(9, 30)].contains (d.month, d.day))
    else .undetermined) = .established ↔ _
  cases hv : d.valid <;> simp [FactStatus.ofBool_eq_established_iff, Prod.mk.injEq]

theorem invalid_pending (d : Ymd) (h : d.valid = false) :
    memorialDay.expected (some d) = .undetermined := by
  change (if d.valid then FactStatus.ofBool (annual.expected.contains (d.month, d.day))
    else .undetermined) = _
  rw [h]
  rfl

theorem state_gap_iff (date : Option Ymd) (ceremony place : FactStatus) :
    stateGap.expected date ceremony place = .established ↔
      memorialDay.expected date = .established ∧
      (ceremony = .negated ∨ place = .negated) := by
  change (memorialDay.expected date).and (ceremony.and place).not = .established ↔ _
  rw [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem grade_iff (rank : Option Ordering) :
    (localGrade.expected rank = .established ↔ rank = some .eq ∨ rank = some .gt) ∧
    (localGrade.expected rank = .undetermined ↔ rank = none) := by
  cases rank with
  | none => decide
  | some r => cases r <;> decide

theorem duty_iff (date : Option Ymd) (roles : Capacity → FactStatus) :
    mustHold.expected date roles = .established ↔
      memorialDay.expected date = .established ∧
        (roles .countyOrHigherLocalGovernment = .established ∨
         roles .militaryDepartment = .established) := by
  change (memorialDay.expected date).and
    ((roles .countyOrHigherLocalGovernment).or ((roles .militaryDepartment).or .negated)) =
    .established ↔ _
  rw [FactStatus.or_negated, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

/-- 各项身份可以并存。任何一项已证，即使其余未核也能确定范围。 -/
theorem assessment_iff (q i : FactStatus) (roles : Capacity → FactStatus) :
    assess.expected q i roles = .established ↔
      (q = .established ∨ i = .established) ∧
      (roles .organ = .established ∨ roles .group = .established ∨
       roles .village = .established ∨ roles .community = .established ∨
       roles .school = .established ∨ roles .enterpriseOrInstitution = .established ∨
       roles .militaryUnit = .established) := by
  change (q.or i).and (.any ([Capacity.organ, .group, .village, .community, .school,
    .enterpriseOrInstitution, .militaryUnit].map roles)) = .established ↔ _
  simp only [List.map_cons, List.map_nil, FactStatus.any, FactStatus.or_negated,
    FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

/-- 日期性质未定而有已证身份，不得把结合实际安排的范围直接排除。 -/
theorem occasion_pending (roles : Capacity → FactStatus)
    (school : roles .school = .established) :
    assess.expected .negated .undetermined roles = .undetermined := by
  change FactStatus.undetermined.and (.any ([Capacity.organ, .group, .village, .community,
    .school, .enterpriseOrInstitution, .militaryUnit].map roles)) = _
  simp only [List.map_cons, List.map_nil, FactStatus.any, school, FactStatus.established_or,
    FactStatus.or_established, FactStatus.and_established]

theorem invitation_iff (held : FactStatus) (invited : Invitee → FactStatus) :
    invitationGap.expected held invited = .established ↔
      held = .established ∧ invited .survivorRepresentative = .negated := by
  change held.and ((invited .survivorRepresentative).and .established).not = .established ↔ _
  rw [FactStatus.and_established, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

/-- 两读法何时恰好出现“确认漏邀”与“日期排除”的分歧。 -/
theorem reading_split (date : Option Ymd) (held : FactStatus) (invited : Invitee → FactStatus) :
    (invitationGap.expected held invited = .established ∧
      dayOnlyGap.expected date held invited = .negated) ↔
    held = .established ∧ invited .survivorRepresentative = .negated ∧
      memorialDay.expected date = .negated := by
  change (_ ∧ (memorialDay.expected date).and (invitationGap.expected held invited) = .negated) ↔ _
  constructor
  · rintro ⟨h, hd⟩
    rw [h, FactStatus.and_established] at hd
    exact ⟨((invitation_iff _ _).mp h).1, ((invitation_iff _ _).mp h).2, hd⟩
  · rintro ⟨hh, hi, hd⟩
    rw [hd, FactStatus.negated_and]
    exact ⟨(invitation_iff _ _).mpr ⟨hh, hi⟩, rfl⟩

/-- 同一单位兼具军队有关部门身份时，第6条的安排空间不消解第5条义务。 -/
theorem concurrent (d : Ymd) (roles : Capacity → FactStatus)
    (day : memorialDay.expected (some d) = .established)
    (dept : roles .militaryDepartment = .established)
    (unit : roles .militaryUnit = .established) (q : FactStatus) :
    mustHold.expected (some d) roles = .established ∧
    assess.expected q .established roles = .established := by
  rw [duty_iff, assessment_iff]
  simp [day, dept, unit]

/-- 县级恰好计入。前一天、后一天及无效日期分别排查。 -/
example :
    let county : Capacity → FactStatus := fun
      | .countyOrHigherLocalGovernment => localGrade.expected (some .eq)
      | _ => .negated
    mustHold.expected (some ⟨2026, 9, 29⟩) county = .negated ∧
    mustHold.expected (some ⟨2026, 9, 30⟩) county = .established ∧
    mustHold.expected (some ⟨2026, 10, 1⟩) county = .negated ∧
    mustHold.expected (some ⟨2026, 9, 31⟩) county = .undetermined ∧
    mustHold.expected none county = .undetermined := by decide

/-- 仅核实为军队有关单位且排除部门身份，不能套用部门的当日义务。 -/
example :
    let unit : Capacity → FactStatus := fun c => .ofBool (c == .militaryUnit)
    mustHold.expected (some ⟨2026, 9, 30⟩) unit = .negated ∧
    assess.expected .negated .established unit = .established := by decide

/-- 假设学校在清明举办活动，已核实漏邀。另对照未办、未核邀请、确认邀请三种情况。 -/
example :
    let school : Capacity → FactStatus := fun c => .ofBool (c == .school)
    assess.expected .established .undetermined school = .established ∧
    invitationGap.expected .established (fun _ => .negated) = .established ∧
    dayOnlyGap.expected (some ⟨2026, 4, 5⟩) .established (fun _ => .negated) = .negated ∧
    invitationGap.expected .negated (fun _ => .negated) = .negated ∧
    invitationGap.expected .established (fun _ => .undetermined) = .undetermined ∧
    invitationGap.expected .established (fun _ => .established) = .negated := by decide

/-- 专查已确认的地方人民政府，排除军队部门身份。漏办与漏邀分别核实。 -/
@[legal_model] def localOmission :
    LegalModel (Option Ymd → Option Ordering → FactStatus → FactStatus) :=
  LegalModel.literal mandatory.reading.source "达到县级的地方人民政府当日未办，才在本路径确认漏办。"
    "针对地方人民政府，不作军队部门身份推断。"
    (fun date rank held =>
      ((memorialDay.expected date).and (localGrade.expected rank)).and held.not)
    (assumptions := ["考察地方人民政府本身，无军队有关部门身份。"])
    (externalFacts := ["活动日期、层级及是否举行纪念活动"])

/-- 原实现中其他身份不在第5条第2款列表内；无论其状态为何，结果均相同。 -/
theorem local_omission_roles_equivalent (date : Option Ymd) (rank : Option Ordering)
    (held other : FactStatus) :
    localOmission.expected date rank held =
      (mustHold.expected date (fun
        | .countyOrHigherLocalGovernment => localGrade.expected rank
        | .militaryDepartment => .negated
        | _ => other)).and held.not := by
  change ((memorialDay.expected date).and (localGrade.expected rank)).and held.not =
    ((memorialDay.expected date).and ((localGrade.expected rank).or .negated)).and held.not
  rw [FactStatus.or_negated]

theorem local_omission_iff (date : Option Ymd) (rank : Option Ordering) (held : FactStatus) :
    localOmission.expected date rank held = .established ↔
      (memorialDay.expected date = .established ∧ (rank = some .eq ∨ rank = some .gt)) ∧
      held = .negated := by
  change ((memorialDay.expected date).and (localGrade.expected rank)).and
    held.not = .established ↔ _
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
    (grade_iff rank).1, FactStatus.not_eq_established_iff]

/-- 同一场活动，不能既确认未办又确认实际举行但漏邀。 -/
theorem distinct_omissions (date : Option Ymd) (rank : Option Ordering) (held : FactStatus)
    (invited : Invitee → FactStatus) (missed : localOmission.expected date rank held = .established) :
    invitationGap.expected held invited = .negated := by
  rw [((local_omission_iff _ _ _).mp missed).2]
  rfl

example :
    let day := some (⟨2026, 9, 30⟩ : Ymd)
    localOmission.expected day (some .lt) .negated = .negated ∧
    localOmission.expected day (some .eq) .negated = .established ∧
    localOmission.expected day none .negated = .undetermined ∧
    localOmission.expected day (some .gt) .undetermined = .undetermined ∧
    stateGap.expected day .established .negated = .established ∧
    stateGap.expected day .established .established = .negated := by decide

/-- 已邀足以排除漏邀。尚未核实是否举办时，仅知未邀仍不足以确认漏邀。 -/
example (held : FactStatus) (invited : Invitee → FactStatus) :
    invitationGap.expected held invited = .negated ↔
      held = .negated ∨ invited .survivorRepresentative = .established := by
  change held.and ((invited .survivorRepresentative).and .established).not = .negated ↔ _
  rw [FactStatus.and_established, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

example :
    invitationGap.expected .undetermined (fun _ => .negated) = .undetermined ∧
    dayOnlyGap.expected none .established (fun _ => .negated) = .undetermined ∧
    dayOnlyGap.expected none .established (fun _ => .established) = .negated ∧
    stateGap.expected (some ⟨2026, 9, 30⟩) .undetermined .negated = .established ∧
    stateGap.expected (some ⟨2026, 9, 30⟩) .undetermined .established = .undetermined := by decide

/-- 限日期对照只额外合取纪念日状态，覆盖全部三态。 -/
theorem day_only_complete (date : Option Ymd) (held : FactStatus) (invited : Invitee → FactStatus) :
    dayOnlyGap.expected date held invited =
      (memorialDay.expected date).and (invitationGap.expected held invited) := by
  rfl

/-- 漏办的明确排除条件，未知层级不等于低于县级。 -/
theorem local_omission_negated_iff (date : Option Ymd) (rank : Option Ordering) (held : FactStatus) :
    localOmission.expected date rank held = .negated ↔
      memorialDay.expected date = .negated ∨ rank = some .lt ∨ held = .established := by
  change ((memorialDay.expected date).and (localGrade.expected rank)).and held.not = .negated ↔ _
  rw [FactStatus.and_eq_negated_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff]
  have hr : localGrade.expected rank = .negated ↔ rank = some .lt := by
    cases rank with
    | none => decide
    | some r => cases r <;> decide
  rw [hr]
  exact or_assoc

/-- 时点均排除或七类身份均排除时，才排除第6条范围。 -/
theorem assessment_negated_iff (q i : FactStatus) (roles : Capacity → FactStatus) :
    assess.expected q i roles = .negated ↔
      (q = .negated ∧ i = .negated) ∨
      (roles .organ = .negated ∧ roles .group = .negated ∧
       roles .village = .negated ∧ roles .community = .negated ∧
       roles .school = .negated ∧ roles .enterpriseOrInstitution = .negated ∧
       roles .militaryUnit = .negated) := by
  change (q.or i).and (.any ([Capacity.organ, .group, .village, .community, .school,
    .enterpriseOrInstitution, .militaryUnit].map roles)) = .negated ↔ _
  simp only [List.map_cons, List.map_nil, FactStatus.any, FactStatus.or_negated,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

end CnLaw.Semantics.HeroesMartyrs.Commemorations
