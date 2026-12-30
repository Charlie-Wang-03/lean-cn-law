import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国各级人民代表大会常务委员会监督法》第46至50条
2024-11-08 修正施行。https://www.hengqin.gov.cn/lab/flfg/fl/content/post_3737349.html

每次只核同一事项、同一阶段和对应主体。证据缺失或冲突的分项未定。
明列权限未匹配只表示该路径无本条支持。实际启动后的义务另核。
-/

namespace CnLaw.Semantics.StandingSupervision.Inquiries
open CnLaw CnLaw.Organization

/-- 核验项目。派员和负责人均含实际到会，听答证据须对应同一到会人。 -/
@[legal_model, legal_non_action] inductive DutyPoint where
  | dispatch | head | listen | answer
  | problem | focus | effectiveness | response
  | study | depth | breadth | researchReport | opinions
  | transfer | consider | submit | timely
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Venue where
  | plenary | joint | group | unlisted
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Report where
  | work | inspection | other
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Body where
  | chair | directors | office
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第47条第1句三种会议形式之外的已核对照，区别于形式待核"]
  Venue.unlisted
attribute [legal_auxiliary "第49条第2款发材料的办事机构，用于检验第50条第2句决定权限的边界"]
  Body.office

@[legal_model] def ordinary : LegalModel (List DutyPoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_039", "2024-11-08"⟩ (.ordinary 46) "1"
    "各级人民代表大会常务委员会会议审议议案和有关报告时，本级人民政府或者有关部门、监察委员会、人民法院或者人民检察院应当派有关负责人员到会，听取意见，回答询问。").literalModel
    "各级人大常委会审议时核派有关负责人员到会及听答。" "限第46条第1款第1句。" [.dispatch, .listen, .answer]

@[legal_model] def ordinaryMapping : LegalModel.EnumerationMapping ordinary :=
  ordinary.mapSingleExplicit "各级人民代表大会常务委员会会议审议议案和有关报告时，本级人民政府或者有关部门、监察委员会、人民法院或者人民检察院应当派有关负责人员到会，听取意见，回答询问" [.dispatch, .listen, .answer]

@[norm_projection] def ordinaryProjection : LegalModel.EnumerationProjection ordinary :=
  ordinaryMapping.statement .duty "本级人民政府或者有关部门、监察委员会、人民法院或者人民检察院"
    (decode := ordinaryMapping.decodeExact "派有关负责人员到会，听取意见，回答询问"
      "各级人民代表大会常务委员会会议审议议案和有关报告时，本级人民政府或者有关部门、监察委员会、人民法院或者人民检察院应当派有关负责人员到会，听取意见，回答询问")
    (prerequisites := ["常务委员会会议审议议案和有关报告时"])

@[legal_model] def venues : LegalModel (List Venue) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_039", "2024-11-08"⟩ (.ordinary 47) "1"
    "各级人民代表大会常务委员会围绕关系改革发展稳定大局和群众切身利益、社会普遍关注的重大问题，可以召开全体会议、联组会议或者分组会议，进行专题询问。").literalModel
    "重大问题专题询问明列三类会议。" "限第47条第1款第1句。" [.plenary, .joint, .group]

@[legal_model] def venuesMapping : LegalModel.EnumerationMapping venues :=
  venues.mapSingleExplicit "各级人民代表大会常务委员会围绕关系改革发展稳定大局和群众切身利益、社会普遍关注的重大问题，可以召开全体会议、联组会议或者分组会议，进行专题询问" [.plenary, .joint, .group]

@[norm_projection] def venuesProjection : LegalModel.EnumerationProjection venues :=
  venuesMapping.statement .permission "各级人民代表大会常务委员会"
    (decode := venuesMapping.decodeExact "召开全体会议、联组会议或者分组会议，进行专题询问"
      "各级人民代表大会常务委员会围绕关系改革发展稳定大局和群众切身利益、社会普遍关注的重大问题，可以召开全体会议、联组会议或者分组会议，进行专题询问")
    (prerequisites := ["围绕关系改革发展稳定大局和群众切身利益、社会普遍关注的重大问题"])

@[legal_model] def special : LegalModel (List DutyPoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_039", "2024-11-08"⟩ (.ordinary 47) "1"
    "本级人民政府及其有关部门、监察委员会、人民法院或者人民检察院的负责人应当到会，听取意见，回答询问。").literalModel
    "实际专题询问核负责人到会及听答。" "限第47条第1款第2句。" [.head, .listen, .answer]

@[legal_model] def specialMapping : LegalModel.EnumerationMapping special :=
  special.mapSingleExplicit "本级人民政府及其有关部门、监察委员会、人民法院或者人民检察院的负责人应当到会，听取意见，回答询问" [.head, .listen, .answer]

@[norm_projection] def specialProjection : LegalModel.EnumerationProjection special :=
  specialMapping.statement .duty "本级人民政府及其有关部门、监察委员会、人民法院或者人民检察院的负责人"
    (decode := specialMapping.decodeExact "到会，听取意见，回答询问"
      "本级人民政府及其有关部门、监察委员会、人民法院或者人民检察院的负责人应当到会，听取意见，回答询问")
    (prerequisites := ["常务委员会进行专题询问"])

@[legal_model] def quality : LegalModel (List DutyPoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_039", "2024-11-08"⟩ (.ordinary 48) "1"
    "专题询问应当坚持问题导向，增强针对性、实效性，积极回应社会关切。").literalModel
    "专题询问四项要求须兼顾。" "限第48条第1款第1句。" [.problem, .focus, .effectiveness, .response]

@[legal_model] def qualityMapping : LegalModel.EnumerationMapping quality :=
  quality.mapSingleExplicit "专题询问应当坚持问题导向，增强针对性、实效性，积极回应社会关切" [.problem, .focus, .effectiveness, .response]

@[norm_projection] def qualityProjection : LegalModel.EnumerationProjection quality :=
  qualityMapping.statement .duty "专题询问"
    (decode := qualityMapping.decodeExact "坚持问题导向，增强针对性、实效性，积极回应社会关切"
      "专题询问应当坚持问题导向，增强针对性、实效性，积极回应社会关切")

@[legal_model] def reports : LegalModel (List Report) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_039", "2024-11-08"⟩ (.ordinary 48) "2"
    "专题询问可以结合审议专项工作报告、执法检查报告或者其他报告进行。").literalModel
    "可结合审议报告，不限于前两类。" "限第48条第2款第1句。" [.work, .inspection, .other]

@[legal_model] def reportsMapping : LegalModel.EnumerationMapping reports :=
  reports.mapSingleExplicit "专题询问可以结合审议专项工作报告、执法检查报告或者其他报告进行" [.work, .inspection, .other]

@[norm_projection] def reportsProjection : LegalModel.EnumerationProjection reports :=
  reportsMapping.statement .permission "专题询问"
    (decode := reportsMapping.decodeExact "结合审议专项工作报告、执法检查报告或者其他报告进行"
      "专题询问可以结合审议专项工作报告、执法检查报告或者其他报告进行")

@[legal_model] def research : LegalModel (List DutyPoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_039", "2024-11-08"⟩ (.ordinary 49) "1"
    "常务委员会开展专题询问前，可以组织开展专题调查研究，深入了解情况，广泛听取意见。").literalModel
    "核会前调研路径，不以调研为询问前提。" "限第49条第1款第1句。" [.study, .depth, .breadth]

@[legal_model] def researchMapping : LegalModel.EnumerationMapping research :=
  research.mapSingleExplicit "常务委员会开展专题询问前，可以组织开展专题调查研究，深入了解情况，广泛听取意见" [.study, .depth, .breadth]

@[norm_projection] def researchProjection : LegalModel.EnumerationProjection research :=
  researchMapping.statement .permission "常务委员会"
    (decode := researchMapping.decodeExact "组织开展专题调查研究，深入了解情况，广泛听取意见"
      "常务委员会开展专题询问前，可以组织开展专题调查研究，深入了解情况，广泛听取意见")
    (prerequisites := ["开展专题询问前"])

@[legal_model] def circulation : LegalModel (List DutyPoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_039", "2024-11-08"⟩ (.ordinary 49) "2"
    "常务委员会办事机构应当及时将有关专题调查研究报告和汇总的有关方面意见发给常务委员会组成人员。").literalModel
    "两类材料分别核及时发给组成人员。" "限第49条第2款第1句。" [.researchReport, .opinions]

@[legal_model] def circulationMapping : LegalModel.EnumerationMapping circulation :=
  circulation.mapSingleExplicit "常务委员会办事机构应当及时将有关专题调查研究报告和汇总的有关方面意见发给常务委员会组成人员" [.researchReport, .opinions]

@[norm_projection] def circulationProjection : LegalModel.EnumerationProjection circulation :=
  circulationMapping.statement .duty "常务委员会办事机构"
    (decode := circulationMapping.decodeExact "及时将有关专题调查研究报告和汇总的有关方面意见发给常务委员会组成人员"
      "常务委员会办事机构应当及时将有关专题调查研究报告和汇总的有关方面意见发给常务委员会组成人员")
    (proceduralTiming := some "及时")

@[legal_model] def handling : LegalModel (List DutyPoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_039", "2024-11-08"⟩ (.ordinary 50) "1"
    "专题询问中提出的意见交由有关国家机关研究处理，有关国家机关应当及时向常务委员会提交研究处理情况报告。").literalModel
    "从交办、研究处理到及时向常委会报告合查。" "限第50条第1款第1句。" [.transfer, .consider, .submit, .timely]

@[legal_model] def handlingMapping : LegalModel.EnumerationMapping handling :=
  handling.mapSingleExplicit "专题询问中提出的意见交由有关国家机关研究处理，有关国家机关应当及时向常务委员会提交研究处理情况报告" [.transfer, .consider, .submit, .timely]

@[norm_projection] def handlingProjection : LegalModel.EnumerationProjection handling :=
  handlingMapping.statement .duty "有关国家机关"
    (decode := handlingMapping.decodeExact "及时向常务委员会提交研究处理情况报告"
      "专题询问中提出的意见交由有关国家机关研究处理，有关国家机关应当及时向常务委员会提交研究处理情况报告")
    (prerequisites := ["专题询问中提出的意见交由有关国家机关研究处理"])
    (proceduralTiming := some "及时")

@[legal_model] def bodies : LegalModel (List Body) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_039", "2024-11-08"⟩ (.ordinary 50) "1"
    "必要时，委员长会议或者主任会议可以决定将研究处理情况报告提请常务委员会审议。").literalModel
    "必要时由对应会议决定是否提请审议。" "限第50条第1款第2句。" [.chair, .directors]

@[legal_model] def bodiesMapping : LegalModel.EnumerationMapping bodies :=
  bodies.mapSingleExplicit "必要时，委员长会议或者主任会议可以决定将研究处理情况报告提请常务委员会审议" [.chair, .directors]

@[norm_projection] def bodiesProjection : LegalModel.EnumerationProjection bodies :=
  bodiesMapping.statement .authority "委员长会议或者主任会议"
    (decode := bodiesMapping.decodeExact "决定将研究处理情况报告提请常务委员会审议"
      "必要时，委员长会议或者主任会议可以决定将研究处理情况报告提请常务委员会审议")
    (prerequisites := ["必要时"])

@[legal_auxiliary "按给定核验项目逐一取证并作三值合取"] private def assess
    (points : List DutyPoint) (e : DutyPoint → FactStatus) :=
  FactStatus.all (points.map e)

@[legal_auxiliary "从核验列表还原逐项证据条件"] private theorem assess_ok
    (points : List DutyPoint) (e : DutyPoint → FactStatus) :
    assess points e = .established ↔ ∀ p ∈ points, e p = .established := by
  simp [assess, FactStatus.all_eq_established_iff]

/-- 无此场景返回 none。适用性未核不因履行资料缺项而判为未履行。 -/
@[legal_auxiliary "条件适用的三值结果包装"] private def withinScope
    (scope result : FactStatus) : Option FactStatus :=
  match scope with
  | .established => some result
  | .negated => none
  | .undetermined => some .undetermined

@[legal_auxiliary "已核范围内的成立条件"] private theorem scoped_ok (s r : FactStatus) :
    withinScope s r = some .established ↔ s = .established ∧ r = .established := by
  cases s <;> simp [withinScope]

@[legal_model] def ordinaryAttendance :
    LegalModel (FactStatus → (DutyPoint → FactStatus) → Option FactStatus) :=
  ordinary.reading.source.literalModel "审议场景内核派员及听答。" "限本级相应机关。"
    (fun scope e => withinScope scope (assess ordinary.expected e))
    (externalFacts := ["常委会会议审议议案和有关报告及对应机关范围、派员到会、听取意见、回答询问。"])

@[legal_model] def specialAttendance :
    LegalModel (FactStatus → (DutyPoint → FactStatus) → Option FactStatus) :=
  special.reading.source.literalModel "专题询问中核负责人本人到会及听答。" "不从计划推定实际举行。"
    (fun scope e => withinScope scope (assess special.expected e))
    (externalFacts := ["实际专题询问及对应本级机关范围、负责人到会、听取意见、回答询问。"])

/-- 普通审议按场景及派员、听取意见和回答询问的情况给出完整结果。 -/
theorem ordinary_attendance_complete (s : FactStatus) (e : DutyPoint → FactStatus) :
    ordinaryAttendance.expected s e = (match s with
      | .established => some ((e .dispatch).and ((e .listen).and (e .answer)))
      | .negated => none
      | .undetermined => some .undetermined) := by
  change withinScope s (assess [.dispatch, .listen, .answer] e) = _
  cases s <;> simp [withinScope, assess, FactStatus.all, FactStatus.and_established]

/-- 专题询问分别核对负责人本人到会、听取意见和回答询问。 -/
theorem special_attendance_complete (s : FactStatus) (e : DutyPoint → FactStatus) :
    specialAttendance.expected s e = (match s with
      | .established => some ((e .head).and ((e .listen).and (e .answer)))
      | .negated => none
      | .undetermined => some .undetermined) := by
  change withinScope s (assess [.head, .listen, .answer] e) = _
  cases s <;> simp [withinScope, assess, FactStatus.all, FactStatus.and_established]

theorem attendance_criteria (s : FactStatus) (e : DutyPoint → FactStatus) :
    (ordinaryAttendance.expected s e = some .established ↔
      s = .established ∧ e .dispatch = .established ∧ e .listen = .established ∧
      e .answer = .established) ∧
    (specialAttendance.expected s e = some .established ↔
      s = .established ∧ e .head = .established ∧ e .listen = .established ∧
      e .answer = .established) := by
  change (withinScope s (assess [.dispatch, .listen, .answer] e) = _ ↔ _) ∧
    (withinScope s (assess [.head, .listen, .answer] e) = _ ↔ _)
  simp [scoped_ok, assess_ok]

theorem dispatch_alone (e : DutyPoint → FactStatus)
    (d : e .dispatch = .established) (l : e .listen = .established)
    (a : e .answer = .established) :
    ordinaryAttendance.expected .established e = some .established ∧
    specialAttendance.expected .established e = some (e .head) := by
  refine ⟨(attendance_criteria _ e).1.mpr ⟨rfl, d, l, a⟩, ?_⟩
  change some (assess [.head, .listen, .answer] e) = _
  simp [assess, FactStatus.all, l, a, FactStatus.and_established]

/-- 会议形式未核与已知未列会议形式分开。 -/
@[legal_model] def meeting : LegalModel (FactStatus → Option Venue → FactStatus) :=
  venues.reading.source.literalModel "议题合格并采用明列会议形式时有本句依据。" "不推定实际召开。"
    (fun topic venue => topic.and (match venue with
      | none => .undetermined
      | some v => .ofBool (decide (v ∈ venues.expected))))
    (externalFacts := ["重大问题整体要件、会议形式。"])

theorem meeting_iff (t : FactStatus) (v : Option Venue) :
    meeting.expected t v = .established ↔ t = .established ∧
      (v = some .plenary ∨ v = some .joint ∨ v = some .group) := by
  cases v with
  | none => cases t <;> decide
  | some v => cases v <;> cases t <;> decide

/-- 已核实的安排，空列表表示单独进行。 -/
@[legal_model] def agenda : LegalModel (List Report → List Report) :=
  reports.reading.source.literalModel "从三类报告中选取实际结合审议的种类。" "按法条顺序去重。"
    (fun selected => reports.expected.filter (fun r => decide (r ∈ selected)))
    (externalFacts := ["实际结合审议的报告类别。"])

@[legal_model] def standards : LegalModel ((DutyPoint → FactStatus) → FactStatus) :=
  quality.reading.source.literalModel "专题询问的四项实质要求逐一核对。" "不以结合审议替代效果核验。"
    (assess quality.expected)
    (externalFacts := ["问题导向、增强针对性和实效性、积极回应社会关切的外部评价。"])

/-- Canonical output is ordered and contains each selected category once. -/
theorem agenda_complete (rs : List Report) :
    agenda.expected rs = [Report.work, .inspection, .other].filter
      (fun r => decide (r ∈ rs)) := by
  rfl

theorem report_choices (rs : List Report) (r : Report) :
    r ∈ agenda.expected rs ↔ r ∈ rs := by
  change r ∈ [Report.work, .inspection, .other].filter (fun x => decide (x ∈ rs)) ↔ _
  cases r <;> simp

theorem standards_iff (e : DutyPoint → FactStatus) :
    standards.expected e = .established ↔ e .problem = .established ∧
      e .focus = .established ∧ e .effectiveness = .established ∧ e .response = .established := by
  change assess [.problem, .focus, .effectiveness, .response] e = _ ↔ _
  simp [assess_ok]

/-- 两个序号在同一事件序列上比较，同日可先后。 -/
@[legal_model] def priorStudy :
    LegalModel (Option (Nat × Nat) → (DutyPoint → FactStatus) → FactStatus) :=
  research.reading.source.literalModel "核所主张的专题调研是否在询问之前并符合本款内容。"
    "未选调研路径无需核验，先后不明用 none。"
    (fun order e => (match order with
      | none => FactStatus.undetermined
      | some (r, q) => .ofBool (decide (r < q))).and (assess research.expected e))
    (externalFacts := ["常委会调研与专题询问的事件序号、组织调研、深入了解、广泛听取。"])

@[legal_model] def sendMaterials : LegalModel ((DutyPoint → FactStatus) → FactStatus) :=
  circulation.reading.source.literalModel "两种材料分别核是否及时发给常委会组成人员。"
    "对有关材料查办事机构履行，材料有无未明则相应项未定。"
    (assess circulation.expected)
    (externalFacts := ["办事机构及时发送调研报告、及时发送汇总意见。"])

/-- Unknown order cannot establish the path; a disproved act still defeats it. -/
theorem prior_unknown_complete (e : DutyPoint → FactStatus) :
    priorStudy.expected none e =
      FactStatus.undetermined.and ((e .study).and ((e .depth).and (e .breadth))) := by
  change FactStatus.undetermined.and (assess [.study, .depth, .breadth] e) = _
  simp [assess, FactStatus.all, FactStatus.and_established]

theorem prior_iff (r q : Nat) (e : DutyPoint → FactStatus) :
    priorStudy.expected (some (r,q)) e = .established ↔ r < q ∧
      e .study = .established ∧ e .depth = .established ∧ e .breadth = .established := by
  change (FactStatus.ofBool (decide (r < q))).and (assess [.study, .depth, .breadth] e) = _ ↔ _
  by_cases h : r < q <;> simp [FactStatus.and_eq_established_iff, assess_ok, h, FactStatus.ofBool]

theorem both_materials (e : DutyPoint → FactStatus) :
    sendMaterials.expected e = .established ↔
      e .researchReport = .established ∧ e .opinions = .established := by
  change assess [.researchReport, .opinions] e = _ ↔ _
  simp [assess_ok]

@[legal_model] def followUp : LegalModel ((DutyPoint → FactStatus) → FactStatus) :=
  handling.reading.source.literalModel "核专题询问意见从交办到研究处理情况报告的履行链。"
    "不把后续提请审议作为报告条件，也不把交办遗漏归责于承办机关。"
    (assess handling.expected)
    (externalFacts := ["交由有关国家机关、研究处理、向常委会提交相应报告、提交及时。"])

@[legal_model] def referral : LegalModel (FactStatus → Option Body → FactStatus) :=
  bodies.reading.source.literalModel "必要时查决定主体是否为相应委员长会议或主任会议。"
    "只查决定权限，不断言已决定或常委会已审议。"
    (fun necessary body => necessary.and (match body with
      | none => .undetermined
      | some b => .ofBool (decide (b ∈ bodies.expected))))
    (externalFacts := ["必要性、同级对应会议或办事机构。"])

theorem follow_up_iff (e : DutyPoint → FactStatus) :
    followUp.expected e = .established ↔ e .transfer = .established ∧
      e .consider = .established ∧ e .submit = .established ∧ e .timely = .established := by
  change assess [.transfer, .consider, .submit, .timely] e = _ ↔ _
  simp [assess_ok]

theorem referral_iff (n : FactStatus) (b : Option Body) :
    referral.expected n b = .established ↔ n = .established ∧
      (b = some .chair ∨ b = some .directors) := by
  cases b with
  | none => cases n <;> decide
  | some b => cases b <;> cases n <;> decide

/-- 交办是承办机关报告义务的适用场景，和整个流程是否完成分开。 -/
@[legal_model] def recipientPerformance :
    LegalModel ((DutyPoint → FactStatus) → Option FactStatus) :=
  handling.reading.source.literalModel "交办后查承办机关研究处理和及时向常委会报告。"
    "未交办时不对该承办机关作出履行评价。"
    (fun e => withinScope (e .transfer) (assess [.consider, .submit, .timely] e))
    (externalFacts := ["专题询问意见交办、承办机关研究处理、向常委会报告、及时性。"])

theorem recipient_cases (e : DutyPoint → FactStatus) :
    (recipientPerformance.expected e = some .established ↔
      followUp.expected e = .established) ∧
    (e .transfer = .negated → recipientPerformance.expected e = none ∧
      followUp.expected e = .negated) ∧
    (e .transfer = .undetermined → recipientPerformance.expected e = some .undetermined) := by
  change (withinScope (e .transfer) (assess [.consider, .submit, .timely] e) = _ ↔ _) ∧
    (_ → withinScope (e .transfer) _ = _ ∧ _) ∧ (_ → withinScope (e .transfer) _ = _)
  refine ⟨by simp [scoped_ok, assess_ok, follow_up_iff], ?_, ?_⟩
  · intro h
    change withinScope (e .transfer) _ = _ ∧
      assess [.transfer, .consider, .submit, .timely] e = _
    simp [h, withinScope, assess, FactStatus.all, FactStatus.and]
  · intro h
    rw [h]
    rfl

theorem unresolved_scope (e : DutyPoint → FactStatus) :
    specialAttendance.expected .undetermined e = some .undetermined ∧
    ordinaryAttendance.expected .negated e = none := by
  exact ⟨rfl, rfl⟩

theorem study_boundary (q : Nat) (e : DutyPoint → FactStatus) :
    priorStudy.expected (some (q,q)) e = .negated ∧
    priorStudy.expected (some (q+1,q)) e = .negated ∧
    priorStudy.expected (some (q,q+1)) (fun _ => .established) = .established := by
  change (FactStatus.ofBool (decide (q < q))).and _ = _ ∧
    (FactStatus.ofBool (decide (q+1 < q))).and _ = _ ∧
    (FactStatus.ofBool (decide (q < q+1))).and _ = _
  have later : ¬ q + 1 < q := by omega
  simp [later, FactStatus.ofBool, FactStatus.and]
  rfl

theorem attendance_failure (s : FactStatus) (e : DutyPoint → FactStatus) :
    (ordinaryAttendance.expected s e = some .negated ↔ s = .established ∧
      (e .dispatch = .negated ∨ e .listen = .negated ∨ e .answer = .negated)) ∧
    (specialAttendance.expected s e = some .negated ↔ s = .established ∧
      (e .head = .negated ∨ e .listen = .negated ∨ e .answer = .negated)) := by
  change (withinScope s (assess [.dispatch, .listen, .answer] e) = _ ↔ _) ∧
    (withinScope s (assess [.head, .listen, .answer] e) = _ ↔ _)
  cases s <;> simp [withinScope, assess, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem meeting_excluded (t : FactStatus) (v : Option Venue) :
    meeting.expected t v = .negated ↔ t = .negated ∨ v = some .unlisted := by
  cases v with
  | none => cases t <;> decide
  | some v => cases v <;> cases t <;> decide

theorem standards_failure (e : DutyPoint → FactStatus) :
    standards.expected e = .negated ↔ e .problem = .negated ∨
      e .focus = .negated ∨ e .effectiveness = .negated ∨ e .response = .negated := by
  change assess [.problem, .focus, .effectiveness, .response] e = _ ↔ _
  simp [assess, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem study_and_materials_failure (order : Option (Nat × Nat)) (e : DutyPoint → FactStatus) :
    (priorStudy.expected order e = .negated ↔
      (∃ r q, order = some (r, q) ∧ q ≤ r) ∨
      e .study = .negated ∨ e .depth = .negated ∨ e .breadth = .negated) ∧
    (sendMaterials.expected e = .negated ↔
      e .researchReport = .negated ∨ e .opinions = .negated) := by
  constructor
  · cases order with
    | none =>
      change FactStatus.and .undetermined (assess [.study, .depth, .breadth] e) = _ ↔ _
      simp [assess, FactStatus.all, FactStatus.and_eq_negated_iff]
    | some pair =>
      obtain ⟨r, q⟩ := pair
      change (FactStatus.ofBool (decide (r < q))).and (assess [.study, .depth, .breadth] e) = _ ↔ _
      by_cases h : r < q <;>
        simp [assess, FactStatus.all, FactStatus.and_eq_negated_iff, FactStatus.ofBool, h,
          ← Nat.not_lt, and_assoc]
  · change assess [.researchReport, .opinions] e = _ ↔ _
    simp [assess, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem handling_failure (e : DutyPoint → FactStatus) :
    (followUp.expected e = .negated ↔ e .transfer = .negated ∨
      e .consider = .negated ∨ e .submit = .negated ∨ e .timely = .negated) ∧
    (recipientPerformance.expected e = some .negated ↔ e .transfer = .established ∧
      (e .consider = .negated ∨ e .submit = .negated ∨ e .timely = .negated)) := by
  change (assess [.transfer, .consider, .submit, .timely] e = _ ↔ _) ∧
    (withinScope (e .transfer) (assess [.consider, .submit, .timely] e) = _ ↔ _)
  cases h : e .transfer <;>
    simp [withinScope, assess, FactStatus.all, FactStatus.and_eq_negated_iff, h]

theorem referral_excluded (n : FactStatus) (b : Option Body) :
    referral.expected n b = .negated ↔ n = .negated ∨ b = some .office := by
  cases b with
  | none => cases n <;> decide
  | some b => cases b <;> cases n <;> decide

-- 普通审议核受派人员。专题询问另核负责人本人，依次为缺席、情况未明、仅证实到会、到会听答均已证实。
example :
    ordinaryAttendance.expected .established
      (fun | .dispatch | .listen | .answer => .established | _ => .undetermined) = some .established ∧
    specialAttendance.expected .established
      (fun | .head => .negated | _ => .undetermined) = some .negated ∧
    specialAttendance.expected .established (fun _ => .undetermined) = some .undetermined ∧
    specialAttendance.expected .established
      (fun | .head => .established | _ => .undetermined) = some .undetermined ∧
    specialAttendance.expected .established
      (fun | .head | .listen | .answer => .established | _ => .undetermined) = some .established := by
  decide

-- 分组会可单独进行。结合其他报告也不能补足未回应社会关切。
example :
    meeting.expected .established (some .group) = .established ∧
    agenda.expected [] = [] ∧
    agenda.expected [.other, .other] = [.other] ∧
    standards.expected (fun p => if p = .response then .negated else .established) = .negated ∧
    meeting.expected .established (some .unlisted) = .negated ∧
    meeting.expected .established none = .undetermined := by decide

example :
    priorStudy.expected none (fun _ => .established) = .undetermined ∧
    sendMaterials.expected (fun p => if p = .opinions then .negated else .established) = .negated ∧
    sendMaterials.expected (fun p => if p = .researchReport then .undetermined else .established)
      = .undetermined := by decide

-- 报告已及时提交仍不当然提请审议。必要时办事机构也不能替代主任会议。
example :
    recipientPerformance.expected (fun _ => .established) = some .established ∧
    referral.expected .negated (some .directors) = .negated ∧
    referral.expected .established (some .office) = .negated ∧
    referral.expected .established (some .directors) = .established ∧
    referral.expected .undetermined (some .chair) = .undetermined ∧
    recipientPerformance.expected (fun p => if p = .timely then .undetermined else .established)
      = some .undetermined := by decide

-- 未核的议题或必要性不能补正明确不符的形式或主体，未知主体也不能当作办事机构。
example :
    meeting.expected .undetermined (some .unlisted) = .negated ∧
    referral.expected .undetermined (some .office) = .negated ∧
    referral.expected .established none = .undetermined ∧
    referral.expected .established (some .chair) = .established := by decide

-- 即使及时性已被否定，交办未核时仍须区分流程评价与承办机关评价。
example :
    let e : DutyPoint → FactStatus := fun p =>
      if p = .transfer then .undetermined else if p = .timely then .negated else .established
    followUp.expected e = .negated ∧ recipientPerformance.expected e = some .undetermined := by
  decide

end CnLaw.Semantics.StandingSupervision.Inquiries
