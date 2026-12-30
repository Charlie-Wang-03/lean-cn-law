import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国学前教育法》第51至56条 · 幼儿园安全与保育教育
2024-11-08 通过，2025-06-01 施行。https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_f87d2d6e02044a51a8298ef377cbe81b.html
先核校车和险情，再核日常制度、康复支持、活动和语言。每次核同一园、同一事项。
主体未确认或不符时不作实体判断。单项缺证或证据冲突记未定，独立充分事实仍可决定结果。
缺口指义务已触发且相应要求未落实，不推定处罚。时效用语由外部核实。
-/

namespace CnLaw.Semantics.Administrative.Preschool.CareSafety
open CnLaw CnLaw.Organization

@[legal_model] private def forGarden (garden result : FactStatus) : FactStatus :=
  if garden = .established then result else .undetermined

@[legal_auxiliary "三值合取的否定条件"]
private theorem missing (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值析取的肯定条件"]
private theorem present (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_model] def bus : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 51 "2"
       "幼儿园使用校车的，应当符合校车安全管理相关规定，保护学前儿童安全。"
     methods := [.literal]
     conclusion := "用车触发专项义务。遵守校车安全管理规定和保护儿童安全缺一即有履行缺口。"
     scopeNote := "只核校车分句，不判断一般安全责任。"
     externalFacts := ["幼儿园身份、实际使用校车、合规和保护落实情况。"] },
   fun garden uses compliant protects =>
     (forGarden garden uses, forGarden garden (uses.and (compliant.and protects).not))⟩

theorem preschool_bus_gap (u c p : FactStatus) :
    (bus.expected .established u c p).1 = u ∧
    ((bus.expected .established u c p).2 = .established ↔
      u = .established ∧ (c = .negated ∨ p = .negated)) ∧
    ((bus.expected .established u c p).2 = .negated ↔
      u = .negated ∨ (c = .established ∧ p = .established)) := by
  cases u <;> cases c <;> cases p <;> decide

@[legal_model] def insurance : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 51 "3"
       "幼儿园应当按照国家有关规定投保校方责任保险。"
     methods := [.literal]
     conclusion := "按国家有关规定核投保缺口，未以使用校车为条件。"
     scopeNote := "只看校方责任保险。"
     externalFacts := ["幼儿园身份、是否按规定投保。"] },
   fun garden insured => forGarden garden insured.not⟩

theorem preschool_no_bus_insurance (c p i : FactStatus) :
    bus.expected .established .negated c p = (.negated, .negated) ∧
    insurance.expected .established i = i.not := by
  cases c <;> cases p <;> cases i <;> decide

/-- 索引的是园方发现的情形，疑似侵害本身可被确证。 -/
@[legal_model, legal_non_action] inductive Danger where
  | harm | suspected | other
  deriving DecidableEq, Repr

@[legal_model] def dangers : LegalModel (List Danger) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 52 "1"
       "受到侵害、疑似受到侵害或者面临其他危险情形"
     methods := [.literal]
     conclusion := "前两类分别取证，其他危险保持开放。"
     scopeNote := "仅分发现情形，不以侵害最终认定为限。"
     externalFacts := ["各类情形是否被园方发现。"] },
   [.harm, .suspected, .other]⟩

@[legal_model] def dangerTerms : LegalModel.EnumerationMapping dangers :=
  { entries := [("受到侵害", [.harm]), ("疑似受到侵害", [.suspected]), ("面临其他危险情形", [.other])] }

/-- 依序返回触发、首组措施缺口和报告缺口。 -/
@[legal_model] private def response (garden trigger measures report : FactStatus) :=
  (forGarden garden trigger, forGarden garden (trigger.and measures.not),
    forGarden garden (trigger.and report.not))

@[legal_model] def discovery : LegalModel (FactStatus → (Danger → FactStatus) → FactStatus → FactStatus →
    FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 52 "1"
       "幼儿园发现学前儿童受到侵害、疑似受到侵害或者面临其他危险情形的，应当立即采取保护措施，并向公安、教育等有关部门报告。"
     methods := [.literal]
     conclusion := "发现任一类即须立即保护并报告。对两项履行分别查缺。"
     scopeNote := "报告对象按公安、教育等有关部门整体核定，未封闭列举。"
     externalFacts := ["园方身份和发现事实、立即保护、向有关部门报告。"] },
   fun garden found protect report =>
     response garden (dangers.expected.foldr (fun d acc => (found d).or acc) .negated) protect report⟩

theorem preschool_discovery_trigger (f : Danger → FactStatus) (p r : FactStatus) :
    ((discovery.expected .established f p r).1 = .established ↔
      f .harm = .established ∨ f .suspected = .established ∨ f .other = .established) ∧
    ((discovery.expected .established f p r).1 = .negated ↔
      f .harm = .negated ∧ f .suspected = .negated ∧ f .other = .negated) := by
  simp [discovery, response, forGarden, dangers, present, FactStatus.or_eq_negated_iff]

theorem preschool_discovery_gaps (f : Danger → FactStatus) (p r : FactStatus) :
    let trigger := (f .harm).or ((f .suspected).or (f .other))
    (discovery.expected .established f p r).2 = (trigger.and p.not, trigger.and r.not) := by
  have tail (x : FactStatus) : x.or .negated = x := by cases x <;> rfl
  simp only [discovery, dangers, List.foldr, response, forGarden, ite_true, tail]

-- 确认侵害且已保护，仍不能把发现侵害算作已报告。
example :
    discovery.expected .established (fun d => if d = .harm then .established else .negated)
      .established .negated = (.established, .negated, .established) := by decide

theorem preschool_suspicion_alone (p r : FactStatus) :
    discovery.expected .established (fun d => if d = .suspected then .established else .negated) p r =
      (.established, p.not, r.not) := by
  cases p <;> cases r <;> decide

@[legal_model] def emergency : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
    FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 52 "2"
       "幼儿园发生突发事件等紧急情况，应当优先保护学前儿童人身安全，立即采取紧急救助和避险措施，并及时向有关部门报告。"
     methods := [.literal]
     conclusion := "园内发生紧急情况独立触发优先保护、立即救助和避险，及时报告另核。"
     scopeNote := "不要求先发现侵害。"
     externalFacts := ["园方身份、紧急情况、优先保护、立即救助、立即避险和及时报告。"] },
   fun garden event priority rescue avoid report =>
     response garden event (priority.and (rescue.and avoid)) report⟩

theorem preschool_emergency_response (event priority rescue avoid report : FactStatus) :
    emergency.expected .established event priority rescue avoid report =
      (event, event.and (priority.and (rescue.and avoid)).not, event.and report.not) := by
  rfl

-- 三项措施均已落实但未报告。事件待核时，报告缺口也待核。
example :
    emergency.expected .established .undetermined .established .established .established .negated =
      (.undetermined, .negated, .undetermined) := by decide

-- 仅缺避险，已及时报告。
example :
    emergency.expected .established .established .established .established .negated .established =
      (.established, .established, .negated) := by decide

theorem preschool_emergency_measures (p r a t : FactStatus) :
    emergency.expected .established .established p r a t =
      (.established, p.not.or (r.not.or a.not), t.not) := by
  cases p <;> cases r <;> cases a <;> cases t <;> decide

@[legal_model] def notice : LegalModel (FactStatus → (Danger → FactStatus) → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 52 "3"
       "发生前两款情形的，幼儿园应当及时通知学前儿童父母或者其他监护人。"
     methods := [.literal, .systematic]
     supporting := [⟨discovery.reading.source, .relatedProvision, "发现危险。"⟩,
                    ⟨emergency.reading.source, .relatedProvision, "发生紧急情况。"⟩]
     conclusion := "任一款情形发生即触发及时通知，分别输出触发和通知缺口。"
     scopeNote := "只取前两款触发分量，措施和部门报告情况不影响通知。"
     externalFacts := ["园方身份、发现事实、紧急情况、是否及时通知父母或其他监护人。"] },
   fun garden found event notified =>
     let d := (discovery.expected garden found .undetermined .undetermined).1
     let e := (emergency.expected garden event .undetermined .undetermined .undetermined .undetermined).1
     let duty := d.or e
     (duty, forGarden garden (duty.and notified.not))⟩

theorem preschool_notice_either (f : Danger → FactStatus) (e n : FactStatus) :
    ((notice.expected .established f e n).1 = .established ↔
      (f .harm = .established ∨ f .suspected = .established ∨ f .other = .established) ∨
        e = .established) ∧
    ((notice.expected .established f e n).1 = .negated ↔
      (f .harm = .negated ∧ f .suspected = .negated ∧ f .other = .negated) ∧ e = .negated) := by
  simp [notice, emergency, response, forGarden, discovery, dangers, present, FactStatus.or_eq_negated_iff]

theorem preschool_notice_gap (f : Danger → FactStatus) (e n : FactStatus) :
    let duty := (notice.expected .established f e n).1
    let gap := (notice.expected .established f e n).2
    (gap = .established ↔ duty = .established ∧ n = .negated) ∧
    (gap = .negated ↔ duty = .negated ∨ n = .established) := by
  have h (a : FactStatus) : (a.and n.not = .established ↔ a = .established ∧ n = .negated) ∧
      (a.and n.not = .negated ↔ a = .negated ∨ n = .established) := by
    cases a <;> cases n <;> decide
  exact h (notice.expected .established f e n).1

theorem preschool_report_without_notice (f : Danger → FactStatus) :
    (emergency.expected .established .established .established .established .established .established).2 =
      (.negated, .negated) ∧
    notice.expected .established f .established .negated = (.established, .established) := by
  simp only [notice]
  cases (discovery.expected .established f .undetermined .undetermined).1 <;> decide

@[legal_model] def daily : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 53 "1"
       "幼儿园应当建立科学合理的一日生活制度，保证户外活动时间"
     methods := [.literal]
     conclusion := "日常制度科学合理与保证户外活动时间是并列要求，合查两项落实情况。"
     scopeNote := "限前两项，不据此认定全部卫生保健工作合格。"
     externalFacts := ["园方身份、制度建立及科学合理性、户外活动时间是否有保障。"] },
   fun garden routine outdoor => forGarden garden (routine.and outdoor)⟩

theorem preschool_daily_outdoors (r o : FactStatus) :
    (daily.expected .established r o = .established ↔ r = .established ∧ o = .established) ∧
    (daily.expected .established r o = .negated ↔ r = .negated ∨ o = .negated) :=
  ⟨FactStatus.and_eq_established_iff r o, missing r o⟩

/-- 每项记录对应同一园或同一个外部机构。自配时按必要性核实。 -/
@[legal_model] structure Resources where
  facilities : FactStatus
  equipment : FactStatus
  professionals : FactStatus

/-- 自配和合作均逐项核对这三种资源。 -/
@[legal_model, legal_non_action] inductive ResourceKind where
  | facilities | equipment | professionals
  deriving DecidableEq, Repr

@[legal_model] def resourceKinds : LegalModel (List ResourceKind) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 54 "1"
       "必要的康复设施、设备和专业康复人员"
     methods := [.literal]
     conclusion := "自配须逐项齐备。合作对象也按同款后半句查这三类资源。"
     scopeNote := "只分资源类别，必要性另核。"
     externalFacts := ["各类资源是否配备。"] },
   [.facilities, .equipment, .professionals]⟩

@[legal_model] def resourceTerms : LegalModel.EnumerationMapping resourceKinds :=
  { entries := [("康复设施", [.facilities]), ("设备", [.equipment]), ("专业康复人员", [.professionals])] }

@[legal_model] private def complete (x : Resources) :=
  let item : ResourceKind → FactStatus
    | .facilities => x.facilities
    | .equipment => x.equipment
    | .professionals => x.professionals
  resourceKinds.expected.foldr (fun k acc => (item k).and acc) .established

/-- 合作方所属类别，身份待查时在对应类别的合作事实中记未定。 -/
@[legal_model, legal_non_action] inductive Provider where
  | specialEducation | rehabilitation
  deriving DecidableEq, Repr

@[legal_model] def providers : LegalModel (List Provider) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 54 "1"
       "特殊教育机构、康复机构"
     methods := [.literal]
     conclusion := "分别核实两类合作对象，任一类可提供合作路径。"
     scopeNote := "机构类别本身不能证明资源齐备。"
     externalFacts := ["合作机构所属类别。"] },
   [.specialEducation, .rehabilitation]⟩

@[legal_model] def providerTerms : LegalModel.EnumerationMapping providers :=
  { entries := [("特殊教育机构", [.specialEducation]), ("康复机构", [.rehabilitation])] }

/-- 每个候选机构分别核实是否为实际合作的其他相应机构，不能合并不同机构的资源。 -/
@[legal_model] structure Partner where
  cooperation : Provider → FactStatus
  resources : Resources

@[legal_model] private def qualified (x : Partner) :=
  (providers.expected.foldr (fun k acc => (x.cooperation k).or acc) .negated).and
    (complete x.resources)

/-- 未列出的合作路径若未排尽，尾项为未定。 -/
@[legal_model] private def partners (xs : List Partner) (exhaustive : FactStatus) :=
  xs.foldr (fun x acc => (qualified x).or acc)
    (if exhaustive = .established then FactStatus.negated else .undetermined)

@[legal_model] def inclusion : LegalModel (FactStatus → FactStatus → Resources → List Partner → FactStatus →
    FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 54 "1"
       "招收残疾儿童的幼儿园应当配备必要的康复设施、设备和专业康复人员，或者与其他具有康复设施、设备和专业康复人员的特殊教育机构、康复机构合作，根据残疾儿童实际情况开展保育教育。"
     methods := [.literal]
     conclusion := "招收触发义务。自配齐备或至少一个合作方合格即可解决资源问题，两条路径均须按实际情况开展保育教育。"
     scopeNote := "依次输出触发、资源缺口和因材施教缺口。只核本条，合作方逐个查验。"
     externalFacts := ["园方身份、招收残疾儿童、自配资源、各合作事实及资源、清单是否穷尽、是否按儿童实际情况保教。"] },
   fun garden admits own xs exhaustive tailored =>
     let provision := (complete own).or (partners xs exhaustive)
     response garden admits provision tailored⟩

theorem preschool_partner_criteria (x : Partner) :
    (qualified x = .established ↔
      (x.cooperation .specialEducation = .established ∨ x.cooperation .rehabilitation = .established) ∧
      x.resources.facilities = .established ∧ x.resources.equipment = .established ∧
      x.resources.professionals = .established) ∧
    (qualified x = .negated ↔
      (x.cooperation .specialEducation = .negated ∧ x.cooperation .rehabilitation = .negated) ∨
      x.resources.facilities = .negated ∨ x.resources.equipment = .negated ∨
      x.resources.professionals = .negated) := by
  simp [qualified, providers, complete, resourceKinds, FactStatus.and_established, present, missing, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_negated_iff]

theorem preschool_partner_search (xs : List Partner) (e : FactStatus) :
    (partners xs e = .established ↔ ∃ x ∈ xs, qualified x = .established) ∧
    (partners xs e = .negated ↔ e = .established ∧ ∀ x ∈ xs, qualified x = .negated) := by
  induction xs with
  | nil => cases e <;> simp [partners]
  | cons x xs ih =>
    change ((qualified x).or (partners xs e) = .established ↔ _) ∧
      ((qualified x).or (partners xs e) = .negated ↔ _)
    simp only [present, FactStatus.or_eq_negated_iff, ih.1, ih.2, List.mem_cons]
    grind

theorem preschool_inclusion_response (admits : FactStatus) (own : Resources) (xs : List Partner)
    (exhaustive tailored : FactStatus) :
    inclusion.expected .established admits own xs exhaustive tailored =
      (admits, admits.and ((complete own).or (partners xs exhaustive)).not, admits.and tailored.not) := by
  rfl

-- 自配全缺、已查明无合作方且未按实际情况保教。招收待核时，两项缺口均待核。
example :
    inclusion.expected .established .undetermined ⟨.negated, .negated, .negated⟩ [] .established .negated =
      (.undetermined, .undetermined, .undetermined) := by decide

theorem preschool_inclusion_gaps (o : Resources) (xs : List Partner) (e t : FactStatus) :
    (inclusion.expected .established .established o xs e t).2.2 = t.not ∧
    ((inclusion.expected .established .established o xs e t).2.1 = .negated ↔
      (o.facilities = .established ∧ o.equipment = .established ∧ o.professionals = .established) ∨
      ∃ x ∈ xs, qualified x = .established) ∧
    ((inclusion.expected .established .established o xs e t).2.1 = .established ↔
      (o.facilities = .negated ∨ o.equipment = .negated ∨ o.professionals = .negated) ∧
      e = .established ∧ ∀ x ∈ xs, qualified x = .negated) := by
  have flip (a : FactStatus) : (a.not = .negated ↔ a = .established) ∧
      (a.not = .established ↔ a = .negated) := by cases a <;> decide
  simp [inclusion, response, forGarden, FactStatus.established_and, (flip _).1, (flip _).2,
    present, FactStatus.or_eq_negated_iff, complete, resourceKinds, FactStatus.and_established, FactStatus.and_eq_established_iff,
    missing, (preschool_partner_search xs e).1, (preschool_partner_search xs e).2]

theorem preschool_admission_trigger (o : Resources) (xs : List Partner) (e t : FactStatus) :
    inclusion.expected .established .negated o xs e t = (.negated, .negated, .negated) ∧
    (inclusion.expected .established .undetermined o xs e .negated).2.2 = .undetermined ∧
    (inclusion.expected .established .established o xs e .negated).2.2 = .established := by
  simp only [inclusion, response, forGarden, ite_true]
  cases (complete o).or (partners xs e) <;> cases t <;> decide

-- 两家机构各缺一项。清单完整才可断定有缺口，未查全时保留未定。
example (e : FactStatus) :
    let a : Partner := ⟨fun k => if k = .specialEducation then .established else .negated,
      ⟨.established, .established, .negated⟩⟩
    let b : Partner := ⟨fun k => if k = .rehabilitation then .established else .negated,
      ⟨.negated, .established, .established⟩⟩
    inclusion.expected .established .established ⟨.negated, .negated, .negated⟩ [a,b] e .established =
      (.established, if e = .established then .established else .undetermined, .negated) := by
  cases e <;> decide

@[legal_model] def activities : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 55 "2"
       "幼儿园应当按照国家有关规定，科学实施符合学前儿童身心发展规律和年龄特点的保育和教育活动，不得组织学前儿童参与商业性活动。"
     methods := [.literal]
     conclusion := "科学实施须兼顾发展规律与年龄特点。组织学前儿童参与商业性活动单独触禁。"
     scopeNote := "前项核依规科学实施，后项核禁令，不从前项推定后项。"
     externalFacts := ["园方身份、依国家规定科学实施且符合身心发展规律、适龄、组织学前儿童参与、活动商业性。"] },
   fun garden development age organizes commercial =>
     (forGarden garden (development.and age), forGarden garden (organizes.and commercial))⟩

theorem preschool_commercial_independent (d a o c : FactStatus) :
    activities.expected .established d a o c = (d.and a, o.and c) ∧
    ((activities.expected .established d a o c).2 = .established ↔
      o = .established ∧ c = .established) ∧
    ((activities.expected .established d a o c).2 = .negated ↔
      o = .negated ∨ c = .negated) :=
  ⟨rfl, FactStatus.and_eq_established_iff o c, missing o c⟩

example : activities.expected .established .established .established .established .established =
    (.established, .established) := rfl

@[legal_model] def language : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 56 "2"
       "幼儿园应当以国家通用语言文字为基本保育教育语言文字，加强学前儿童普通话教育，提高学前儿童说普通话的能力。"
     methods := [.literal]
     conclusion := "基本语言文字、加强普通话教育和提高口语能力分别核实。"
     scopeNote := "仅核本款三项的落实情况，不将基本理解为唯一，不设能力分数线或据此归责。"
     externalFacts := ["园方身份、国家通用语言文字的基本地位、加强普通话教育、说普通话能力提高情况。"] },
   fun garden basic teaching progress => forGarden garden (basic.and (teaching.and progress))⟩

theorem preschool_language_components (b t p : FactStatus) :
    (language.expected .established b t p = .established ↔
      b = .established ∧ t = .established ∧ p = .established) ∧
    (language.expected .established b t p = .negated ↔
      b = .negated ∨ t = .negated ∨ p = .negated) := by
  simp [language, forGarden, FactStatus.and_eq_established_iff, missing]

-- 对主体不符或未核定的输入，各入口均不作实体判断。
example (g : FactStatus) (h : g ≠ .established) (f : Danger → FactStatus)
    (a b c d e : FactStatus) (o : Resources) (xs : List Partner) :
    let u := FactStatus.undetermined
    bus.expected g a b c = (u,u) ∧ insurance.expected g a = u ∧
    discovery.expected g f a b = (u,u,u) ∧ emergency.expected g a b c d e = (u,u,u) ∧
    notice.expected g f a b = (u,u) ∧ daily.expected g a b = u ∧
    inclusion.expected g a o xs b c = (u,u,u) ∧ activities.expected g a b c d = (u,u) ∧
    language.expected g a b c = u := by
  simp only [bus, insurance, discovery, emergency, notice, daily, inclusion, activities,
    language, response, forGarden, h, ite_false]
  decide

-- 逐一锁定主引和辅引的条款位置，空列表也参与检查。
example :
    let loc := fun s : LawSource.SourceText => (s.provision.article, s.provision.paragraph)
    [bus.reading, insurance.reading, dangers.reading, discovery.reading, emergency.reading,
     notice.reading, daily.reading, resourceKinds.reading, providers.reading, inclusion.reading, activities.reading,
     language.reading].map (fun r => (loc r.source, r.supporting.map (fun x => loc x.source))) =
    [((51,"2"),[]), ((51,"3"),[]), ((52,"1"),[]), ((52,"1"),[]), ((52,"2"),[]),
     ((52,"3"),[(52,"1"),(52,"2")]), ((53,"1"),[]), ((54,"1"),[]), ((54,"1"),[]), ((54,"1"),[]),
     ((55,"2"),[]), ((56,"2"),[])] := by rfl

end CnLaw.Semantics.Administrative.Preschool.CareSafety
