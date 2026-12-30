import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国标准化法》监督管理、举报投诉与责任衔接

2017-11-04 修订，依第45条自 2018-01-01 施行（`cn_05_007`）。本模块只处理第32、33、34、35、40条，
固定语料 `corpus/national/cn_05_007/articles`。第24、42条已由 `StandardNumbering` 建模，
第27条已由 `Transactions` 建模，本模块不重复。

建模边界：
* 第32条主体为县级以上人民政府标准化行政主管部门、有关行政主管部门（含国务院有关行政主管部门），
  对标准制定与实施的两类监督职权；条文无“地方”限定，该“县级以上”层级条件不替代第34、40条的主体范围。
* 第33条严格区分“尚未协商”与“协商不成”；国务院标准化协调机制只在组织协商后协商不成时启动。
* 第34、40条主体限于国务院有关行政主管部门以及设区的市级以上地方人民政府标准化行政主管部门；
  “设区的市级以上”只限定地方机关，不套用于国务院有关行政主管部门。第40条以第34条的
  要求说明情况、限期改正及未按要求改正为前置；事实不明不得推出后续责任。
* 第35条按原文分别建模举报投诉资格、受理渠道公开、安排人员受理、实名举报人或者投诉人
  结果告知、举报人保密、依据国家有关规定对举报人奖励六项内容，不增设利害关系条件，
  不编造奖励条件、标准或当然获奖结论。
* 第40条仅针对国家机关责任，不混入第42条社会团体、企业编号义务。
* 未核实的违反事实、是否改正等一律保持待核，不并入否定或肯定。
-/

namespace CnLaw.Semantics.MarketDuties.StandardSupervisionAndRemedies

open CnLaw CnLaw.Organization

/-! ## 固定法源（2017-11-04 修订版） -/

@[legal_source] def art32 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_007", "2017-11-04", .ordinary 32, "1"⟩
  quotation := "县级以上人民政府标准化行政主管部门、有关行政主管部门依据法定职责,对标准的制定进行指导和监督，对标准的实施进行监督检查。"

@[legal_source] def art33 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_007", "2017-11-04", .ordinary 33, "1"⟩
  quotation := "国务院有关行政主管部门在标准制定、实施过程中出现争议的，由国务院标准化行政主管部门组织协商；协商不成的，由国务院标准化协调机制解决。"

@[legal_source] def art34 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_007", "2017-11-04", .ordinary 34, "1"⟩
  quotation := "国务院有关行政主管部门、设区的市级以上地方人民政府标准化行政主管部门未依照本法规定对标准进行编号、复审或者备案的，国务院标准化行政主管部门应当要求其说明情况，并限期改正。"

@[legal_source] def art35p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_007", "2017-11-04", .ordinary 35, "1"⟩
  quotation := "任何单位或者个人有权向标准化行政主管部门、有关行政主管部门举报、投诉违反本法规定的行为。"

@[legal_source] def art35p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_007", "2017-11-04", .ordinary 35, "2"⟩
  quotation := "标准化行政主管部门、有关行政主管部门应当向社会公开受理举报、投诉的电话、信箱或者电子邮件地址，并安排人员受理举报、投诉。对实名举报人或者投诉人，受理举报、投诉的行政主管部门应当告知处理结果，为举报人保密，并按照国家有关规定对举报人给予奖励。"

@[legal_source] def art40p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_007", "2017-11-04", .ordinary 40, "1"⟩
  quotation := "国务院有关行政主管部门、设区的市级以上地方人民政府标准化行政主管部门未依照本法规定对标准进行编号或者备案，又未依照本法第三十四条的规定改正的，由国务院标准化行政主管部门撤销相关标准编号或者公告废止未备案标准；对负有责任的领导人员和直接责任人员依法给予处分。"

@[legal_source] def art40p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_007", "2017-11-04", .ordinary 40, "2"⟩
  quotation := "国务院有关行政主管部门、设区的市级以上地方人民政府标准化行政主管部门未依照本法规定对其制定的标准进行复审，又未依照本法第三十四条的规定改正的，对负有责任的领导人员和直接责任人员依法给予处分。"

/-! ## 共用主体分类与范围 -/

/-- 标准化行政主管部门 / 有关行政主管部门。仅作建模分类维度，不是单条明列清单。 -/
@[legal_model, legal_non_action] inductive AgencyKind where
  | standardization
  | relevant
  deriving DecidableEq, Repr

attribute [legal_auxiliary "标准化行政主管部门这一部门类别的建模分类维度"]
  AgencyKind.standardization
attribute [legal_auxiliary "有关行政主管部门这一部门类别的建模分类维度"]
  AgencyKind.relevant

/-- 机关层级。`stateCouncil` 指国务院有关部门，其余为地方人民政府所属部门层级。 -/
@[legal_model, legal_non_action] inductive GovLevel where
  | stateCouncil
  | province
  | districtedCity
  | county
  | townshipOrBelow
  deriving DecidableEq, Repr

attribute [legal_auxiliary "国务院有关部门的层级标记，不适用设区的市级以上地方限制"]
  GovLevel.stateCouncil
attribute [legal_auxiliary "省级人民政府所属部门的层级标记"] GovLevel.province
attribute [legal_auxiliary "设区的市级人民政府所属部门的层级标记"] GovLevel.districtedCity
attribute [legal_auxiliary "县级人民政府所属部门的层级标记"] GovLevel.county
attribute [legal_auxiliary "乡级及以下层级标记，用于排除第32条主体"] GovLevel.townshipOrBelow

/-- 法条所称行政主管部门及其层级。类别与层级分别成维，不由名称推断。 -/
@[legal_model] structure Agency where
  kind : AgencyKind
  level : GovLevel
  deriving DecidableEq, Repr

/-- 第32条文字主体：县级以上人民政府标准化行政主管部门、有关行政主管部门。
条文无“地方”限定，国务院有关行政主管部门与本条主体范围相容；乡级及以下不在“县级以上”范围内。 -/
@[legal_auxiliary "第32条主体范围判断：县级以上人民政府所属两类部门（含国务院有关行政主管部门）"]
def inArt32Scope (a : Agency) : Bool :=
  match a.level with
  | .stateCouncil | .province | .districtedCity | .county => true
  | .townshipOrBelow => false

/-- 第34、40条文字主体：国务院有关行政主管部门，或者设区的市级以上地方人民政府
标准化行政主管部门。“设区的市级以上”只限定地方机关，不套用于国务院有关行政主管部门。 -/
@[legal_auxiliary "第34、40条主体范围判断：保留国务院有关行政主管部门与设区的市级以上地方标准化部门两类"]
def regulatedByArt34Or40 (a : Agency) : Bool :=
  match a.kind with
  | .relevant =>
    match a.level with
    | .stateCouncil => true
    | _ => false
  | .standardization =>
    match a.level with
    | .province | .districtedCity => true
    | _ => false

/-! ## 第32条：标准制定指导监督与标准实施监督检查 -/

/-- 第32条审查输入：机关及是否处于法定职责范围。 -/
@[legal_model] structure Supervision32 where
  agency : Agency
  withinStatutoryDuties : FactStatus
  deriving DecidableEq, Repr

/-- 第32条前段：对标准的制定进行指导和监督。 -/
@[legal_model] def formulationGuidance : LegalModel (Supervision32 → FactStatus) :=
  LegalModel.literal art32
    "县级以上人民政府标准化行政主管部门、有关行政主管部门依据法定职责，对标准的制定进行指导和监督。"
    "只判断第32条对标准制定的指导和监督。主体为县级以上人民政府所属两类部门（条文无“地方”限定，含国务院有关行政主管部门），并须在法定职责范围内；不将本条层级条件移用于第34、40条。"
    (fun x => (FactStatus.ofBool (inArt32Scope x.agency)).and x.withinStatutoryDuties)
    (externalFacts := ["主体所属部门类别及人民政府层级", "是否属于法定职责范围"])

/-- 第32条后段：对标准的实施进行监督检查。 -/
@[legal_model] def implementationInspection : LegalModel (Supervision32 → FactStatus) :=
  LegalModel.literal art32
    "县级以上人民政府标准化行政主管部门、有关行政主管部门依据法定职责，对标准的实施进行监督检查。"
    "只判断第32条对标准实施的监督检查。与制定环节的指导监督分别输出；同样以县级以上人民政府所属两类部门（含国务院有关行政主管部门）和法定职责为前提，不替代第34、40条责任条件。"
    (fun x => (FactStatus.ofBool (inArt32Scope x.agency)).and x.withinStatutoryDuties)
    (externalFacts := ["主体所属部门类别及人民政府层级", "是否属于法定职责范围"])

theorem formulationGuidance_iff (x : Supervision32) :
    (formulationGuidance.expected x = .established ↔
      inArt32Scope x.agency = true ∧ x.withinStatutoryDuties = .established) ∧
    (formulationGuidance.expected x = .negated ↔
      inArt32Scope x.agency = false ∨ x.withinStatutoryDuties = .negated) := by
  cases x with
  | mk agency duty =>
    simp only [formulationGuidance, LegalModel.literal]
    cases inArt32Scope agency <;> cases duty <;>
      simp [FactStatus.ofBool, FactStatus.and_eq_established_iff,
        FactStatus.and_eq_negated_iff]

theorem implementationInspection_iff (x : Supervision32) :
    (implementationInspection.expected x = .established ↔
      inArt32Scope x.agency = true ∧ x.withinStatutoryDuties = .established) ∧
    (implementationInspection.expected x = .negated ↔
      inArt32Scope x.agency = false ∨ x.withinStatutoryDuties = .negated) := by
  cases x with
  | mk agency duty =>
    simp only [implementationInspection, LegalModel.literal]
    cases inArt32Scope agency <;> cases duty <;>
      simp [FactStatus.ofBool, FactStatus.and_eq_established_iff,
        FactStatus.and_eq_negated_iff]

/-- 反例：县级标准化行政主管部门属第32条主体，但不属第34、40条“设区的市级以上”地方主体。 -/
theorem art32_county_scope_not_art34_subject :
    formulationGuidance.expected ⟨⟨.standardization, .county⟩, .established⟩ = .established ∧
    regulatedByArt34Or40 ⟨.standardization, .county⟩ = false := by
  constructor <;> decide

/-- 第32条不将国务院有关行政主管部门排除在主体范围外；县级仍不属第34、40条地方主体。 -/
theorem art32_stateCouncil_in_scope :
    inArt32Scope ⟨.standardization, .stateCouncil⟩ = true ∧
    inArt32Scope ⟨.relevant, .stateCouncil⟩ = true ∧
    formulationGuidance.expected ⟨⟨.standardization, .stateCouncil⟩, .established⟩ = .established ∧
    implementationInspection.expected ⟨⟨.relevant, .stateCouncil⟩, .established⟩ = .established := by
  decide

/-! ## 第33条：国务院有关部门争议的协商与协调机制 -/

/-- 国务院标准化行政主管部门组织协商后的进展状态。“尚未协商”与“协商不成”分开。 -/
@[legal_model, legal_non_action] inductive ConsultationStatus where
  | notConvened
  | pending
  | settled
  | failed
  deriving DecidableEq, Repr

attribute [legal_auxiliary "尚未组织协商的进展状态，不是协商不成"]
  ConsultationStatus.notConvened
attribute [legal_auxiliary "已组织协商但结果未明的进展状态"]
  ConsultationStatus.pending
attribute [legal_auxiliary "协商已经成功，排除协调机制解决"]
  ConsultationStatus.settled
attribute [legal_auxiliary "已经组织协商且协商不成的状态，才进入协调机制"]
  ConsultationStatus.failed

/-- 第33条争议事实与协商进展。 -/
@[legal_model] structure Dispute where
  betweenStateCouncilDepartments : FactStatus
  inFormulationOrImplementation : FactStatus
  consultation : ConsultationStatus
  deriving DecidableEq, Repr

/-- 组织协商前提的纯事实判定核心，不单独标记为法源模型，避免同一第33条前段模型被后续模型共享引用导致绑定重叠。 -/
@[legal_auxiliary "第33条组织协商前提的纯事实核心，供两个模型共享，不独立构成法律规则"]
private def consultationBase (d : Dispute) : FactStatus :=
  d.betweenStateCouncilDepartments.and d.inFormulationOrImplementation

/-- 第33条前段：争议出现时由国务院标准化行政主管部门组织协商。 -/
@[legal_model] def consultationTrigger : LegalModel (Dispute → FactStatus) :=
  LegalModel.literal art33
    "国务院有关行政主管部门在标准制定、实施过程中出现争议的，由国务院标准化行政主管部门组织协商。"
    "前提是争议发生于国务院有关行政主管部门且出现在标准制定、实施过程中；满足即触发组织协商，不以协商结果或是否已协商为条件。"
    consultationBase
    (externalFacts := ["争议主体是否为国务院有关行政主管部门", "争议是否出现于标准制定、实施过程中"])

/-- 第33条后段：协商不成的，由国务院标准化协调机制解决。尚未协商不得视为协商不成。 -/
@[legal_model] def coordinationMechanismTrigger : LegalModel (Dispute → FactStatus) :=
  LegalModel.literal art33
    "协商不成的，由国务院标准化协调机制解决。"
    "须先由国务院标准化行政主管部门组织协商且协商不成。尚未组织协商不视为协商不成；协商结果未明保持待核；协商成功排除协调机制。"
    (fun d =>
      let base := consultationBase d
      match d.consultation with
      | .failed => base
      | .settled => .negated
      | .pending => if base = .negated then .negated else .undetermined
      | .notConvened => .negated)
    (supporting := [.related art33 "组织协商是进入协调机制的前置程序"])

theorem consultationTrigger_iff (d : Dispute) :
    (consultationTrigger.expected d = .established ↔
      d.betweenStateCouncilDepartments = .established ∧
      d.inFormulationOrImplementation = .established) ∧
    (consultationTrigger.expected d = .negated ↔
      d.betweenStateCouncilDepartments = .negated ∨
      d.inFormulationOrImplementation = .negated) := by
  cases d with
  | mk dept process status =>
    simp only [consultationTrigger, LegalModel.literal, consultationBase]
    cases dept <;> cases process <;>
      simp [FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem coordinationMechanismTrigger_iff (d : Dispute) :
    coordinationMechanismTrigger.expected d = .established ↔
      consultationTrigger.expected d = .established ∧
      d.consultation = .failed := by
  cases d with
  | mk dept process status =>
    simp only [coordinationMechanismTrigger, LegalModel.literal]
    cases status <;> cases dept <;> cases process <;>
      simp [consultationTrigger, LegalModel.literal, consultationBase, FactStatus.and]

theorem coordinationMechanismTrigger_negated_iff (d : Dispute) :
    coordinationMechanismTrigger.expected d = .negated ↔
      d.consultation = .settled ∨ d.consultation = .notConvened ∨
        d.betweenStateCouncilDepartments = .negated ∨
        d.inFormulationOrImplementation = .negated := by
  rcases d with ⟨dept, proc, status⟩
  cases status <;> cases dept <;> cases proc <;> decide

theorem coordinationMechanismTrigger_undetermined_iff (d : Dispute) :
    coordinationMechanismTrigger.expected d = .undetermined ↔
      (d.consultation = .failed ∧
        ((d.betweenStateCouncilDepartments = .undetermined ∧
            d.inFormulationOrImplementation ≠ .negated) ∨
          (d.betweenStateCouncilDepartments ≠ .negated ∧
            d.inFormulationOrImplementation = .undetermined))) ∨
      (d.consultation = .pending ∧
        d.betweenStateCouncilDepartments ≠ .negated ∧
        d.inFormulationOrImplementation ≠ .negated) := by
  rcases d with ⟨dept, proc, status⟩
  cases status <;> cases dept <;> cases proc <;> decide

/-- 反例：尚未组织协商不等于协商不成，不得直接触发协调机制。 -/
theorem unconsulted_not_failed (d : Dispute) (h : d.consultation = .notConvened) :
    d.consultation ≠ .failed ∧
    coordinationMechanismTrigger.expected d = .negated := by
  refine ⟨by rw [h]; decide, ?_⟩
  simp [coordinationMechanismTrigger, LegalModel.literal, h]

/-- 协商已启动但结果未明：除前提已被否定外，协调机制保持待核。 -/
theorem pending_coordination_undetermined (d : Dispute) (h : d.consultation = .pending)
    (hbase : consultationTrigger.expected d = .established) :
    coordinationMechanismTrigger.expected d = .undetermined := by
  have hb : consultationBase d = .established := hbase
  simp [coordinationMechanismTrigger, LegalModel.literal, h, hb]

/-- 协商成功排除协调机制。 -/
theorem settled_no_coordination (d : Dispute) (h : d.consultation = .settled) :
    coordinationMechanismTrigger.expected d = .negated := by
  simp [coordinationMechanismTrigger, LegalModel.literal, h]

/-! ## 第34条：要求说明情况并限期改正 -/

/-- 第34条列明的三类义务。 -/
@[legal_model, legal_non_action] inductive StandardDuty where
  | numbering
  | review
  | filing
  deriving DecidableEq, Repr

/-- 第34条“编号、复审或者备案”的明列模型。 -/
@[legal_model] def standardDuties : LegalModel (List StandardDuty) :=
  LegalModel.literal art34
    "第34条明列编号、复审、备案三类义务，分别核对。"
    "仅登记本条三类义务，不表示三者互斥或成立其一即成立其余。"
    [StandardDuty.numbering, StandardDuty.review, StandardDuty.filing]

@[legal_model] def standardDutyTerms : LegalModel.EnumerationMapping standardDuties :=
  standardDuties.mapAtoms
    [("编号", StandardDuty.numbering),
     ("复审", StandardDuty.review),
     ("备案", StandardDuty.filing)]

/-- 三类违反事实各自独立三态，不共用一个布尔变量。 -/
@[legal_model] structure ViolationFacts where
  numberingBreach : FactStatus
  reviewBreach : FactStatus
  filingBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def violationOf : LegalModel (ViolationFacts → StandardDuty → FactStatus) :=
  LegalModel.literal art34
    "编号、复审、备案三类违反事实各自独立，按类别分别读取。"
    "只读取对应类别的三态事实，不在类别之间推导。"
    (fun f k => match k with
      | .numbering => f.numberingBreach
      | .review => f.reviewBreach
      | .filing => f.filingBreach)
    (externalFacts := ["编号、复审、备案各义务的违反事实"])

/-- 第34条审查对象：主体范围与三类违反事实。 -/
@[legal_model] structure Art34Case where
  subject : Agency
  violations : ViolationFacts
  deriving DecidableEq, Repr

/-- 第34条：适格主体未依法编号、复审或者备案时，国务院标准化行政主管部门
应当要求其说明情况，并限期改正。 -/
@[legal_model] def art34Duty : LegalModel (Art34Case → FactStatus) :=
  LegalModel.literal art34
    "国务院有关行政主管部门、设区的市级以上地方人民政府标准化行政主管部门未依照本法规定对标准进行编号、复审或者备案的，国务院标准化行政主管部门应当要求其说明情况，并限期改正。"
    "义务在适格主体存在编号、复审或者备案任一违反事实时发生。三类违反分别三态；待核既不当作成立也不当作否定。主体范围同时保留国务院有关行政主管部门和设区的市级以上地方标准化行政主管部门。"
    (fun c =>
      let scope := FactStatus.ofBool (regulatedByArt34Or40 c.subject)
      scope.and (c.violations.numberingBreach.or
        (c.violations.reviewBreach.or c.violations.filingBreach)))
    (externalFacts := ["主体是否属于第34条所列两类机关", "编号、复审、备案违反事实"])

/-- 第34条程序事实：是否已要求说明情况、是否已限期改正、是否已按要求改正。 -/
@[legal_model] structure Art34Process where
  explanationRequired : FactStatus
  correctionDeadlineSet : FactStatus
  correctedAsRequired : FactStatus
  deriving DecidableEq, Repr

/-- 第34条程序启动的纯事实判定核心，不单独标记为法源模型，避免多个第40条后果共享同一模型引用造成绑定重叠。 -/
@[legal_auxiliary "第34条程序启动的纯事实核心，供不同模型共享，不独立构成法律规则"]
private def art34ProcedureCore (p : Art34Process) : FactStatus :=
  p.explanationRequired.and p.correctionDeadlineSet

/-- 要求说明情况与限期改正均须查证，任一待核或否定都不认定第34条程序已完整启动。 -/
@[legal_model] def art34ProcedureInitiated : LegalModel (Art34Process → FactStatus) :=
  LegalModel.literal art34
    "国务院标准化行政主管部门应当要求其说明情况，并限期改正。"
    "要求说明情况与限期改正两项均须查明成立，才认定第34条程序已完整启动；任一未查明或未要求时，不得认定后续第40条改正前置完成。"
    art34ProcedureCore
    (externalFacts := ["是否已要求说明情况", "是否已限期改正"])

theorem art34Duty_iff (c : Art34Case) :
    (art34Duty.expected c = .established ↔
      regulatedByArt34Or40 c.subject = true ∧
      (c.violations.numberingBreach = .established ∨
       c.violations.reviewBreach = .established ∨
       c.violations.filingBreach = .established)) ∧
    (art34Duty.expected c = .negated ↔
      regulatedByArt34Or40 c.subject = false ∨
      (c.violations.numberingBreach = .negated ∧
       c.violations.reviewBreach = .negated ∧
       c.violations.filingBreach = .negated)) := by
  cases c with
  | mk subject v =>
    simp only [art34Duty, LegalModel.literal]
    cases h : regulatedByArt34Or40 subject <;>
      cases v.numberingBreach <;> cases v.reviewBreach <;> cases v.filingBreach <;>
      simp [FactStatus.ofBool, FactStatus.and_eq_established_iff,
        FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff,
        FactStatus.or_eq_negated_iff]

theorem violationOf_iff (f : ViolationFacts) (k : StandardDuty) :
    violationOf.expected f k =
      match k with
      | .numbering => f.numberingBreach
      | .review => f.reviewBreach
      | .filing => f.filingBreach := rfl

theorem art34Procedure_iff (p : Art34Process) :
    (art34ProcedureInitiated.expected p = .established ↔
      p.explanationRequired = .established ∧
      p.correctionDeadlineSet = .established) ∧
    (art34ProcedureInitiated.expected p = .negated ↔
      p.explanationRequired = .negated ∨
      p.correctionDeadlineSet = .negated) := by
  cases p with
  | mk e d c =>
    simp only [art34ProcedureInitiated, LegalModel.literal, art34ProcedureCore]
    cases e <;> cases d <;>
      simp [FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 反例：仅编号违反成立时即触发第34条义务，不因复审、备案未成立而受影响。 -/
theorem art34_single_violation_triggers :
    art34Duty.expected
      ⟨⟨.relevant, .stateCouncil⟩,
        ⟨.established, .negated, .negated⟩⟩ = .established ∧
    art34Duty.expected
      ⟨⟨.standardization, .county⟩,
        ⟨.established, .negated, .negated⟩⟩ = .negated := by
  decide

/-- 反例：三类违反事实均待核时义务待核，不得认定成立也不得认定否定。 -/
theorem art34_unknown_stays_undetermined :
    art34Duty.expected
      ⟨⟨.relevant, .stateCouncil⟩,
        ⟨.undetermined, .undetermined, .undetermined⟩⟩ = .undetermined := by
  decide

/-- 国务院有关行政主管部门不因“设区的市级以上”地方层级限制而被排除在第34条之外。 -/
theorem art34_stateCouncil_department_in_scope :
    regulatedByArt34Or40 ⟨.relevant, .stateCouncil⟩ = true ∧
    art34Duty.expected
      ⟨⟨.relevant, .stateCouncil⟩,
        ⟨.negated, .negated, .established⟩⟩ = .established := by
  decide

/-! ## 第40条：跨第34条的责任链 -/

/-- 第40条审查对象：主体范围、违反事实、第34条程序事实与复审标准归属。 -/
@[legal_model] structure Art40Case where
  subject : Agency
  violations : ViolationFacts
  numberingProcess : Art34Process
  filingProcess : Art34Process
  reviewProcess : Art34Process
  ownStandard : FactStatus
  deriving DecidableEq, Repr

/-- 第40条“又未依照本法第三十四条的规定改正”的纯事实判定核心：第34条程序已启动且未按要求改正。
`correctedAsRequired = .negated` 表示未改正（恰满足改正失败）；`correctedAsRequired = .established`
表示已按要求改正，才排除后续责任。 -/
@[legal_auxiliary "第40条改正失败前提的纯事实核心，供不同输出共享，不独立构成法律规则"]
private def correctionFailureCore (p : Art34Process) : FactStatus :=
  (art34ProcedureCore p).and (FactStatus.not p.correctedAsRequired)

/-- 第40条“未依照本法第三十四条的规定改正”的前置条件：
须已依第34条要求说明情况并限期改正，且未按要求改正。 -/
@[legal_model] def correctionFailure : LegalModel (Art34Process → FactStatus) :=
  LegalModel.literal art40p1
    "又未依照本法第三十四条的规定改正的：须已依第34条要求说明情况并限期改正，且未按要求改正。"
    "要求说明情况、限期改正或是否按要求改正任一未查明，不认定未改正；已按要求改正的排除后续责任；第34条程序尚未启动时本条件不成立。`correctedAsRequired = .negated` 表示未改正，不表示“改正事实被否定即不追责”。"
    correctionFailureCore
    (supporting := [.related art34 "第34条要求说明情况并限期改正的前置程序"])

/-- 第40条第一款前段：未依法编号且未依第34条改正的，撤销相关标准编号。 -/
@[legal_model] def revocationOfNumber : LegalModel (Art40Case → FactStatus) :=
  LegalModel.literal art40p1
    "国务院有关行政主管部门、设区的市级以上地方人民政府标准化行政主管部门未依照本法规定对标准进行编号，又未依照本法第三十四条的规定改正的，由国务院标准化行政主管部门撤销相关标准编号。"
    "以适格主体、未依法编号成立、该编号义务对应的第34条程序启动且未按要求改正为前提。未备案不触发撤号；第34条改正前置事实不明时不认定撤号责任成立。是否仍有可撤销编号等执行标的另核。"
    (fun c =>
      let scope := FactStatus.ofBool (regulatedByArt34Or40 c.subject)
      (scope.and c.violations.numberingBreach).and (correctionFailureCore c.numberingProcess))
    (externalFacts := ["主体范围", "未依法编号事实", "第34条要求说明与限期改正事实", "是否按要求改正"])

/-- 第40条第一款前段：未依法备案且未依第34条改正的，公告废止未备案标准。 -/
@[legal_model] def repealUnfiledStandard : LegalModel (Art40Case → FactStatus) :=
  LegalModel.literal art40p1
    "国务院有关行政主管部门、设区的市级以上地方人民政府标准化行政主管部门未依照本法规定对标准进行备案，又未依照本法第三十四条的规定改正的，由国务院标准化行政主管部门公告废止未备案标准。"
    "以适格主体、未依法备案成立、该备案义务对应的第34条程序启动且未按要求改正为前提。未编号不触发公告废止；第34条改正前置事实不明时不认定公告废止责任成立。"
    (fun c =>
      let scope := FactStatus.ofBool (regulatedByArt34Or40 c.subject)
      (scope.and c.violations.filingBreach).and (correctionFailureCore c.filingProcess))
    (externalFacts := ["主体范围", "未依法备案事实", "第34条要求说明与限期改正事实", "是否按要求改正"])

/-- 第40条第一款后段：对未编号或者未备案且未依第34条改正的责任人员给予处分。
逐义务关联改正事实：未编号按编号义务的改正事实、未备案按备案义务的改正事实分别判断。 -/
@[legal_model] def sanctionForNumberingOrFiling : LegalModel (Art40Case → FactStatus) :=
  LegalModel.literal art40p1
    "对未依照本法规定编号或者备案、又未依照本法第三十四条的规定改正的部门中负有责任的领导人员和直接责任人员依法给予处分。"
    "以适格主体、未编号或者未备案任一成立，且该义务对应的第34条程序启动并按要求改正未成为前提；不要求已实际撤销编号或公告废止。"
    (fun c =>
      let scope := FactStatus.ofBool (regulatedByArt34Or40 c.subject)
      let numberingFail := c.violations.numberingBreach.and (correctionFailureCore c.numberingProcess)
      let filingFail := c.violations.filingBreach.and (correctionFailureCore c.filingProcess)
      scope.and (numberingFail.or filingFail))
    (externalFacts := ["主体范围", "未编号或者未备案事实", "第34条要求说明与限期改正事实", "是否按要求改正"])

/-- 第40条第二款：对未依法复审其制定的标准且未依第34条改正的责任人员给予处分。
本款不含撤销编号或者公告废止。 -/
@[legal_model] def sanctionForReview : LegalModel (Art40Case → FactStatus) :=
  LegalModel.literal art40p2
    "国务院有关行政主管部门、设区的市级以上地方人民政府标准化行政主管部门未依照本法规定对其制定的标准进行复审，又未依照本法第三十四条的规定改正的，对负有责任的领导人员和直接责任人员依法给予处分。"
    "以适格主体、未依法复审且涉案标准属其制定、复审义务对应的第34条程序启动且未按要求改正为前提。本款仅规定人员处分，不含撤销编号或者公告废止标准。"
    (fun c =>
      let scope := FactStatus.ofBool (regulatedByArt34Or40 c.subject)
      let review := c.violations.reviewBreach.and c.ownStandard
      (scope.and review).and (correctionFailureCore c.reviewProcess))
    (supporting := [.related art34 "第34条要求说明情况并限期改正的前置程序",
      .related art40p1 "第一款编号或者备案路径的责任效果"])
    (externalFacts := ["主体范围", "未依法复审及标准属其制定的事实", "第34条要求说明与限期改正事实", "是否按要求改正"])

theorem correctionFailure_iff (p : Art34Process) :
    (correctionFailure.expected p = .established ↔
      art34ProcedureInitiated.expected p = .established ∧
      p.correctedAsRequired = .negated) ∧
    (correctionFailure.expected p = .negated ↔
      art34ProcedureInitiated.expected p = .negated ∨
      p.correctedAsRequired = .established) := by
  cases p with
  | mk e d c =>
    simp only [correctionFailure, LegalModel.literal, correctionFailureCore,
      art34ProcedureInitiated, LegalModel.literal, art34ProcedureCore]
    cases e <;> cases d <;> cases c <;>
      simp [FactStatus.and, FactStatus.not]

theorem revocationOfNumber_iff (c : Art40Case) :
    (revocationOfNumber.expected c = .established ↔
      regulatedByArt34Or40 c.subject = true ∧
      c.violations.numberingBreach = .established ∧
      correctionFailure.expected c.numberingProcess = .established) ∧
    (revocationOfNumber.expected c = .negated ↔
      regulatedByArt34Or40 c.subject = false ∨
      c.violations.numberingBreach = .negated ∨
      correctionFailure.expected c.numberingProcess = .negated) := by
  cases c with
  | mk subject v pn pf pr own =>
    simp only [revocationOfNumber, LegalModel.literal]
    cases h : regulatedByArt34Or40 subject <;>
      cases v.numberingBreach <;>
      cases hc : correctionFailureCore pn <;>
      simp [FactStatus.ofBool, FactStatus.and, correctionFailure,
        LegalModel.literal, hc]

theorem repealUnfiledStandard_iff (c : Art40Case) :
    (repealUnfiledStandard.expected c = .established ↔
      regulatedByArt34Or40 c.subject = true ∧
      c.violations.filingBreach = .established ∧
      correctionFailure.expected c.filingProcess = .established) ∧
    (repealUnfiledStandard.expected c = .negated ↔
      regulatedByArt34Or40 c.subject = false ∨
      c.violations.filingBreach = .negated ∨
      correctionFailure.expected c.filingProcess = .negated) := by
  cases c with
  | mk subject v pn pf pr own =>
    simp only [repealUnfiledStandard, LegalModel.literal]
    cases h : regulatedByArt34Or40 subject <;>
      cases v.filingBreach <;>
      cases hc : correctionFailureCore pf <;>
      simp [FactStatus.ofBool, FactStatus.and, correctionFailure,
        LegalModel.literal, hc]

theorem sanctionForNumberingOrFiling_iff (c : Art40Case) :
    sanctionForNumberingOrFiling.expected c = .established ↔
      regulatedByArt34Or40 c.subject = true ∧
      ((c.violations.numberingBreach = .established ∧
          correctionFailure.expected c.numberingProcess = .established) ∨
        (c.violations.filingBreach = .established ∧
          correctionFailure.expected c.filingProcess = .established)) := by
  cases c with
  | mk subject v pn pf pr own =>
    simp only [sanctionForNumberingOrFiling, LegalModel.literal]
    cases h : regulatedByArt34Or40 subject <;>
      cases v.numberingBreach <;> cases v.filingBreach <;>
      cases hn : correctionFailureCore pn <;> cases hf : correctionFailureCore pf <;>
      simp [FactStatus.ofBool, FactStatus.and, FactStatus.or, correctionFailure,
        LegalModel.literal, hn, hf]

theorem sanctionForNumberingOrFiling_negated_iff (c : Art40Case) :
    sanctionForNumberingOrFiling.expected c = .negated ↔
      regulatedByArt34Or40 c.subject = false ∨
      ((c.violations.numberingBreach = .negated ∨
          correctionFailure.expected c.numberingProcess = .negated) ∧
        (c.violations.filingBreach = .negated ∨
          correctionFailure.expected c.filingProcess = .negated)) := by
  cases c with
  | mk subject v pn pf pr own =>
    simp only [sanctionForNumberingOrFiling, LegalModel.literal]
    cases h : regulatedByArt34Or40 subject <;>
      cases v.numberingBreach <;> cases v.filingBreach <;>
      cases hn : correctionFailureCore pn <;> cases hf : correctionFailureCore pf <;>
      simp [FactStatus.ofBool, FactStatus.and, FactStatus.or, correctionFailure,
        LegalModel.literal, hn, hf]

theorem sanctionForNumberingOrFiling_unknown_not_negated :
    sanctionForNumberingOrFiling.expected
      ⟨⟨.standardization, .province⟩, ⟨.undetermined, .negated, .negated⟩,
        ⟨.established, .established, .negated⟩, ⟨.established, .established, .negated⟩,
        ⟨.established, .established, .negated⟩, .negated⟩ = .undetermined := by
  simp [sanctionForNumberingOrFiling, LegalModel.literal, regulatedByArt34Or40,
    correctionFailureCore, art34ProcedureCore, FactStatus.ofBool, FactStatus.and,
    FactStatus.or, FactStatus.not]

theorem sanctionForReview_iff (c : Art40Case) :
    (sanctionForReview.expected c = .established ↔
      regulatedByArt34Or40 c.subject = true ∧
      c.violations.reviewBreach = .established ∧
      c.ownStandard = .established ∧
      correctionFailure.expected c.reviewProcess = .established) ∧
    (sanctionForReview.expected c = .negated ↔
      regulatedByArt34Or40 c.subject = false ∨
      c.violations.reviewBreach = .negated ∨
      c.ownStandard = .negated ∨
      correctionFailure.expected c.reviewProcess = .negated) := by
  cases c with
  | mk subject v pn pf pr own =>
    simp only [sanctionForReview, LegalModel.literal]
    cases h : regulatedByArt34Or40 subject <;>
      cases v.reviewBreach <;> cases own <;>
      cases hc : correctionFailureCore pr <;>
      simp [FactStatus.ofBool, FactStatus.and, correctionFailure,
        LegalModel.literal, hc]

/-- 反例：仅未复审且未按要求改正的，只能触发第二款人员处分，不得推出撤销编号或公告废止。 -/
theorem review_only_no_revocation (own : FactStatus) :
    let p : Art34Process := ⟨.established, .established, .negated⟩
    let c : Art40Case :=
      ⟨⟨.relevant, .stateCouncil⟩,
        ⟨.negated, .established, .negated⟩, p, p, p, own⟩
    revocationOfNumber.expected c = .negated ∧
    repealUnfiledStandard.expected c = .negated := by
  intro c
  simp [c, revocationOfNumber, repealUnfiledStandard, LegalModel.literal,
    regulatedByArt34Or40, correctionFailureCore, art34ProcedureCore,
    FactStatus.ofBool, FactStatus.and, FactStatus.not]

/-- 仅未复审且未按要求改正的，第二款人员处分在标准属其制定时成立。 -/
theorem review_only_sanction_for_own_standard :
    let p : Art34Process := ⟨.established, .established, .negated⟩
    let c : Art40Case :=
      ⟨⟨.relevant, .stateCouncil⟩,
        ⟨.negated, .established, .negated⟩, p, p, p, .established⟩
    sanctionForReview.expected c = .established := by
  intro c
  decide

/-- 反例：未编号与未备案的法定后果分别判断，不相互混同。 -/
theorem unnumbered_unfiled_distinguish :
    let process : Art34Process := ⟨.established, .established, .negated⟩
    let numberingOnly : Art40Case :=
      ⟨⟨.standardization, .districtedCity⟩,
        ⟨.established, .negated, .negated⟩, process, process, process, .negated⟩
    let filingOnly : Art40Case :=
      ⟨⟨.standardization, .districtedCity⟩,
        ⟨.negated, .negated, .established⟩, process, process, process, .negated⟩
    revocationOfNumber.expected numberingOnly = .established ∧
    repealUnfiledStandard.expected numberingOnly = .negated ∧
    repealUnfiledStandard.expected filingOnly = .established ∧
    revocationOfNumber.expected filingOnly = .negated := by
  simp [revocationOfNumber, repealUnfiledStandard, LegalModel.literal,
    regulatedByArt34Or40, correctionFailureCore, art34ProcedureCore,
    FactStatus.ofBool, FactStatus.and, FactStatus.not]

/-- 审查 B3 反例：同一案件编号义务已按要求改正、备案义务未改正时，分项规则须排除编号
路径并保留未备案路径，不得用同一改正事实互相套用。 -/
theorem partial_correction_distinguishes_paths :
    let pn : Art34Process := ⟨.established, .established, .established⟩
    let pf : Art34Process := ⟨.established, .established, .negated⟩
    let pr : Art34Process := ⟨.established, .established, .negated⟩
    let c : Art40Case :=
      ⟨⟨.standardization, .districtedCity⟩,
        ⟨.established, .negated, .established⟩, pn, pf, pr, .negated⟩
    revocationOfNumber.expected c = .negated ∧
    repealUnfiledStandard.expected c = .established ∧
    sanctionForNumberingOrFiling.expected c = .established ∧
    sanctionForReview.expected c = .negated := by
  simp [revocationOfNumber, repealUnfiledStandard, sanctionForNumberingOrFiling,
    sanctionForReview, LegalModel.literal, regulatedByArt34Or40, correctionFailureCore,
    art34ProcedureCore, FactStatus.ofBool, FactStatus.and, FactStatus.or, FactStatus.not]

/-- 反例：第34条改正前置程序事实不明时，不得推出第40条后续责任成立。 -/
theorem unknown_prerequisite_no_liability :
    let p : Art34Process := ⟨.undetermined, .established, .negated⟩
    let c : Art40Case :=
      ⟨⟨.relevant, .stateCouncil⟩,
        ⟨.established, .negated, .negated⟩, p, p, p, .negated⟩
    revocationOfNumber.expected c = .undetermined ∧
    sanctionForNumberingOrFiling.expected c = .undetermined := by
  simp [revocationOfNumber, sanctionForNumberingOrFiling, LegalModel.literal,
    regulatedByArt34Or40, correctionFailureCore, art34ProcedureCore,
    FactStatus.ofBool, FactStatus.and, FactStatus.or, FactStatus.not]

/-- 第34条程序尚未启动（要求说明情况或限期改正未成立）时，第40条各项责任均不成立。 -/
theorem no_liability_without_procedure (c : Art40Case)
    (hn : art34ProcedureInitiated.expected c.numberingProcess = .negated)
    (hf : art34ProcedureInitiated.expected c.filingProcess = .negated)
    (hr : art34ProcedureInitiated.expected c.reviewProcess = .negated) :
    revocationOfNumber.expected c ≠ .established ∧
    repealUnfiledStandard.expected c ≠ .established ∧
    sanctionForNumberingOrFiling.expected c ≠ .established ∧
    sanctionForReview.expected c ≠ .established := by
  have hcfn : correctionFailureCore c.numberingProcess = .negated := by
    have h' : art34ProcedureCore c.numberingProcess = .negated := hn
    simp [correctionFailureCore, h', FactStatus.negated_and]
  have hcff : correctionFailureCore c.filingProcess = .negated := by
    have h' : art34ProcedureCore c.filingProcess = .negated := hf
    simp [correctionFailureCore, h', FactStatus.negated_and]
  have hcfr : correctionFailureCore c.reviewProcess = .negated := by
    have h' : art34ProcedureCore c.reviewProcess = .negated := hr
    simp [correctionFailureCore, h', FactStatus.negated_and]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [revocationOfNumber, LegalModel.literal, hcfn, FactStatus.and_negated]
  · simp [repealUnfiledStandard, LegalModel.literal, hcff, FactStatus.and_negated]
  · simp [sanctionForNumberingOrFiling, LegalModel.literal, hcfn, hcff,
      FactStatus.and_negated, FactStatus.or_negated]
  · simp [sanctionForReview, LegalModel.literal, hcfr, FactStatus.and_negated]

/-- 已经按要求改正的，排除第40条对应义务的后续责任。 -/
theorem corrected_no_liability (c : Art40Case)
    (hn : c.numberingProcess.correctedAsRequired = .established)
    (hf : c.filingProcess.correctedAsRequired = .established)
    (hr : c.reviewProcess.correctedAsRequired = .established) :
    revocationOfNumber.expected c = .negated ∧
    repealUnfiledStandard.expected c = .negated ∧
    sanctionForNumberingOrFiling.expected c = .negated ∧
    sanctionForReview.expected c = .negated := by
  have hcfn : correctionFailureCore c.numberingProcess = .negated := by
    simp [correctionFailureCore, art34ProcedureCore, hn, FactStatus.not, FactStatus.and_negated]
  have hcff : correctionFailureCore c.filingProcess = .negated := by
    simp [correctionFailureCore, art34ProcedureCore, hf, FactStatus.not, FactStatus.and_negated]
  have hcfr : correctionFailureCore c.reviewProcess = .negated := by
    simp [correctionFailureCore, art34ProcedureCore, hr, FactStatus.not, FactStatus.and_negated]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [revocationOfNumber, LegalModel.literal, hcfn, FactStatus.and_negated]
  · simp [repealUnfiledStandard, LegalModel.literal, hcff, FactStatus.and_negated]
  · simp [sanctionForNumberingOrFiling, LegalModel.literal, hcfn, hcff,
      FactStatus.and_negated, FactStatus.or_negated]
  · simp [sanctionForReview, LegalModel.literal, hcfr, FactStatus.and_negated]

/-- 第34条程序事实待核时，对应第40条责任不成立。 -/
theorem undetermined_procedure_not_established (c : Art40Case)
    (hn : art34ProcedureInitiated.expected c.numberingProcess = .undetermined)
    (hf : art34ProcedureInitiated.expected c.filingProcess = .undetermined)
    (hr : art34ProcedureInitiated.expected c.reviewProcess = .undetermined) :
    revocationOfNumber.expected c ≠ .established ∧
    repealUnfiledStandard.expected c ≠ .established ∧
    sanctionForNumberingOrFiling.expected c ≠ .established ∧
    sanctionForReview.expected c ≠ .established := by
  have hcfn : correctionFailure.expected c.numberingProcess ≠ .established := by
    intro he; have h1 := (correctionFailure_iff c.numberingProcess).1.mp he
    rw [hn] at h1; exact (by decide : FactStatus.undetermined ≠ FactStatus.established) h1.1
  have hcff : correctionFailure.expected c.filingProcess ≠ .established := by
    intro he; have h1 := (correctionFailure_iff c.filingProcess).1.mp he
    rw [hf] at h1; exact (by decide : FactStatus.undetermined ≠ FactStatus.established) h1.1
  have hcfr : correctionFailure.expected c.reviewProcess ≠ .established := by
    intro he; have h1 := (correctionFailure_iff c.reviewProcess).1.mp he
    rw [hr] at h1; exact (by decide : FactStatus.undetermined ≠ FactStatus.established) h1.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro he; exact hcfn ((revocationOfNumber_iff c).1.mp he).2.2
  · intro he; exact hcff ((repealUnfiledStandard_iff c).1.mp he).2.2
  · intro he; rcases ((sanctionForNumberingOrFiling_iff c).mp he).2 with h | h
    · exact hcfn h.2
    · exact hcff h.2
  · intro he; exact hcfr ((sanctionForReview_iff c).1.mp he).2.2.2

/-- 是否按要求改正待核时，对应第40条责任不成立。 -/
theorem undetermined_correction_not_established (c : Art40Case)
    (hn : c.numberingProcess.correctedAsRequired = .undetermined)
    (hf : c.filingProcess.correctedAsRequired = .undetermined)
    (hr : c.reviewProcess.correctedAsRequired = .undetermined) :
    revocationOfNumber.expected c ≠ .established ∧
    repealUnfiledStandard.expected c ≠ .established ∧
    sanctionForNumberingOrFiling.expected c ≠ .established ∧
    sanctionForReview.expected c ≠ .established := by
  have hcfn : correctionFailure.expected c.numberingProcess ≠ .established := by
    intro he; have h1 := (correctionFailure_iff c.numberingProcess).1.mp he
    rw [hn] at h1; exact (by decide : FactStatus.undetermined ≠ FactStatus.negated) h1.2
  have hcff : correctionFailure.expected c.filingProcess ≠ .established := by
    intro he; have h1 := (correctionFailure_iff c.filingProcess).1.mp he
    rw [hf] at h1; exact (by decide : FactStatus.undetermined ≠ FactStatus.negated) h1.2
  have hcfr : correctionFailure.expected c.reviewProcess ≠ .established := by
    intro he; have h1 := (correctionFailure_iff c.reviewProcess).1.mp he
    rw [hr] at h1; exact (by decide : FactStatus.undetermined ≠ FactStatus.negated) h1.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro he; exact hcfn ((revocationOfNumber_iff c).1.mp he).2.2
  · intro he; exact hcff ((repealUnfiledStandard_iff c).1.mp he).2.2
  · intro he; rcases ((sanctionForNumberingOrFiling_iff c).mp he).2 with h | h
    · exact hcfn h.2
    · exact hcff h.2
  · intro he; exact hcfr ((sanctionForReview_iff c).1.mp he).2.2.2

/-- 反例：第40条不适用于乡级或低于设区的市级的地方标准化部门；也不把社会团体、企业
编号义务混入。 -/
theorem art40_subject_boundary :
    regulatedByArt34Or40 ⟨.standardization, .county⟩ = false ∧
    revocationOfNumber.expected
      ⟨⟨.standardization, .county⟩,
        ⟨.established, .negated, .negated⟩,
        ⟨.established, .established, .negated⟩,
        ⟨.established, .established, .negated⟩,
        ⟨.established, .established, .negated⟩, .negated⟩ = .negated ∧
    regulatedByArt34Or40 ⟨.relevant, .stateCouncil⟩ = true ∧
    regulatedByArt34Or40 ⟨.standardization, .province⟩ = true ∧
    regulatedByArt34Or40 ⟨.standardization, .districtedCity⟩ = true := by
  simp [revocationOfNumber, LegalModel.literal, regulatedByArt34Or40,
    correctionFailureCore, art34ProcedureCore, FactStatus.ofBool,
    FactStatus.and, FactStatus.not]

/-- 审查 B4 主体边界独立刻画：不依赖被测函数本身定义。 -/
theorem inArt32Scope_iff_level (a : Agency) :
    inArt32Scope a = true ↔ a.level ≠ .townshipOrBelow := by
  cases a with
  | mk k l => cases k <;> cases l <;> decide

theorem regulatedByArt34Or40_iff_structural (a : Agency) :
    regulatedByArt34Or40 a = true ↔
      (a.kind = .relevant ∧ a.level = .stateCouncil) ∨
      (a.kind = .standardization ∧
        (a.level = .province ∨ a.level = .districtedCity)) := by
  cases a with
  | mk k l => cases k <;> cases l <;> decide

/-! ## 第35条：举报、投诉权利与受理义务 -/

/-- 第35条举报投诉主体类别：任何单位或者个人。 -/
@[legal_model, legal_non_action] inductive ReporterKind where
  | unit
  | individual
  deriving DecidableEq, Repr

@[legal_model] def reporterKinds : LegalModel (List ReporterKind) :=
  LegalModel.literal art35p1
    "任何单位或者个人有权举报、投诉。"
    "仅列单位与个人两类主体，不附加利害关系、实名或者其他条件。"
    [ReporterKind.unit, ReporterKind.individual]

@[legal_model] def reporterKindTerms : LegalModel.EnumerationMapping reporterKinds :=
  reporterKinds.mapAtoms
    [("单位", ReporterKind.unit), ("个人", ReporterKind.individual)]

/-- 投诉对象类别：举报人/投诉人（用于后续结果告知、保密与奖励的主体范围）。 -/
@[legal_model, legal_non_action] inductive PetitionerKind where
  | reporter
  | complainant
  deriving DecidableEq, Repr

attribute [legal_auxiliary "举报人这一原文主体类别"]
  PetitionerKind.reporter
attribute [legal_auxiliary "投诉人这一原文主体类别"]
  PetitionerKind.complainant

/-- 举报、投诉权利审查输入：主体、受理部门类别与所指行为是否违反本法。 -/
@[legal_model] structure ReportRequest where
  reporter : ReporterKind
  recipient : Agency
  reportedViolation : FactStatus
  deriving DecidableEq, Repr

/-- 第35条第一款：任何单位或者个人有权举报、投诉违反本法规定的行为。
不设利害关系或其他额外资格限制，受理对象为标准化行政主管部门或者有关行政主管部门。 -/
@[legal_model] def reportRight : LegalModel (ReportRequest → FactStatus) :=
  LegalModel.literal art35p1
    "任何单位或者个人有权向标准化行政主管部门、有关行政主管部门举报、投诉违反本法规定的行为。"
    "主体为单位或者个人均同；受理部门为标准化行政主管部门或者有关行政主管部门。仅以行为违反本法为事实前提，不附加利害关系、实名或者其他条件。"
    (fun r => r.reportedViolation)
    (externalFacts := ["被举报、投诉的行为是否违反本法规定"])

theorem reportRight_iff (r : ReportRequest) :
    reportRight.expected r = r.reportedViolation ∧
    (reportRight.expected r = .established ↔ r.reportedViolation = .established) := by
  exact ⟨rfl, Iff.rfl⟩

/-- 举报投诉权利不因举报人种类、受理部门类别或层级而改变，也不含利害关系要件。 -/
theorem reportRight_independent_of_identity (r : ReportRequest) (k : ReporterKind)
    (a : Agency) :
    reportRight.expected { r with reporter := k, recipient := a } =
      reportRight.expected r := rfl

/-- 第35条第二款第一句：向社会公开受理举报、投诉的电话、信箱或者电子邮件地址。 -/
@[legal_model] structure ChannelDisclosure where
  department : Agency
  phone : FactStatus
  mailbox : FactStatus
  email : FactStatus
  deriving DecidableEq, Repr

/-- 三种渠道择一公开即履行；三者均查明未公开才否定；无已公开渠道且存在待核时待核。 -/
@[legal_model] def channelDisclosureCompliance : LegalModel (ChannelDisclosure → FactStatus) :=
  LegalModel.literal art35p2
    "标准化行政主管部门、有关行政主管部门应当向社会公开受理举报、投诉的电话、信箱或者电子邮件地址。"
    "公开电话、信箱、电子邮件地址任一渠道即履行；三者均查明未公开才否定；无已公开渠道且存在待核时保持待核。"
    (fun d => d.phone.or (d.mailbox.or d.email))
    (externalFacts := ["是否向社会公开受理举报、投诉的电话、信箱或者电子邮件地址"])

theorem channelDisclosureCompliance_iff (d : ChannelDisclosure) :
    (channelDisclosureCompliance.expected d = .established ↔
      d.phone = .established ∨ d.mailbox = .established ∨ d.email = .established) ∧
    (channelDisclosureCompliance.expected d = .negated ↔
      d.phone = .negated ∧ d.mailbox = .negated ∧ d.email = .negated) := by
  cases d with
  | mk dept p m e =>
    simp [channelDisclosureCompliance, LegalModel.literal,
      FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 任一渠道已公开即足以履行，不要求三种渠道同时公开。 -/
theorem channel_any_one_suffices :
    channelDisclosureCompliance.expected
      ⟨⟨.standardization, .province⟩, .established, .negated, .negated⟩ = .established ∧
    channelDisclosureCompliance.expected
      ⟨⟨.standardization, .province⟩, .negated, .negated, .negated⟩ = .negated := by
  simp [channelDisclosureCompliance, LegalModel.literal, FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff]

/-- 第35条第二款第一句后段：安排人员受理举报、投诉。 -/
@[legal_model] structure PersonnelArrangement where
  department : Agency
  personnelAssigned : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def personnelAcceptanceCompliance :
    LegalModel (PersonnelArrangement → FactStatus) :=
  LegalModel.literal art35p2
    "标准化行政主管部门、有关行政主管部门应当安排人员受理举报、投诉。"
    "以是否安排人员受理举报、投诉为核验事实；与公开渠道义务分别判断。"
    (fun x => x.personnelAssigned)
    (externalFacts := ["是否安排人员受理举报、投诉"])

theorem personnelAcceptanceCompliance_iff (x : PersonnelArrangement) :
    personnelAcceptanceCompliance.expected x = x.personnelAssigned := rfl

/-- 第35条第二款第二句：对实名举报人或者投诉人告知处理结果。 -/
@[legal_model] structure ResultNoticeCase where
  acceptingDepartment : Agency
  petitioner : PetitionerKind
  realName : FactStatus
  resultNotified : FactStatus
  deriving DecidableEq, Repr

/-- 告知处理结果的义务仅对实名举报人或者投诉人产生。 -/
@[legal_model] def resultNotificationDuty :
    LegalModel (ResultNoticeCase → FactStatus) :=
  LegalModel.literal art35p2
    "对实名举报人或者投诉人，受理举报、投诉的行政主管部门应当告知处理结果。"
    "义务触发要件为实名（举报人或者投诉人均可）；匿名者不触发本项；是否实名未查清时待核。"
    (fun c => c.realName)
    (externalFacts := ["举报人或者投诉人是否实名"])

theorem resultNotificationDuty_eq (c : ResultNoticeCase) :
    resultNotificationDuty.expected c = c.realName := rfl

theorem resultNotificationDuty_negated_iff (c : ResultNoticeCase) :
    resultNotificationDuty.expected c = .negated ↔ c.realName = .negated := by
  rw [resultNotificationDuty_eq]

/-- 受理部门未向实名举报人或者投诉人告知处理结果的违反状态。 -/
@[legal_model] def resultNotificationBreach :
    LegalModel (ResultNoticeCase → FactStatus) :=
  LegalModel.literal art35p2
    "对实名举报人或者投诉人，受理举报、投诉的行政主管部门应当告知处理结果。"
    "已实名且未告知处理结果时违反成立；未实名（义务未触发）或者已告知时否定；实名或者告知事实待核且无否定要件时待核。"
    (fun c => c.realName.and (FactStatus.not c.resultNotified))
    (externalFacts := ["是否实名", "是否已告知处理结果"])

theorem resultNotificationBreach_iff (c : ResultNoticeCase) :
    (resultNotificationBreach.expected c = .established ↔
      c.realName = .established ∧ c.resultNotified = .negated) ∧
    (resultNotificationBreach.expected c = .negated ↔
      c.realName = .negated ∨ c.resultNotified = .established) := by
  simp [resultNotificationBreach, LegalModel.literal,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

/-- 第35条第二款第二句：为举报人保密。原文主体仅称“举报人”，不自行扩至投诉人。 -/
@[legal_model] structure ConfidentialityCase where
  acceptingDepartment : Agency
  petitioner : PetitionerKind
  confidential : FactStatus
  deriving DecidableEq, Repr

/-- 保密义务仅对举报人。是否实名不影响本项。 -/
@[legal_model] def reporterConfidentialityDuty :
    LegalModel (ConfidentialityCase → FactStatus) :=
  LegalModel.literal art35p2
    "受理举报、投诉的行政主管部门为举报人保密。"
    "原文主体为举报人；投诉人不在本句保密义务的主体措辞内，不自行扩大。是否实名不影响本项义务。"
    (fun c => match c.petitioner with
      | .reporter => .established
      | .complainant => .negated)

theorem reporterConfidentialityDuty_eq (c : ConfidentialityCase) :
    reporterConfidentialityDuty.expected c =
      (match c.petitioner with
       | .reporter => .established
       | .complainant => .negated) := rfl

theorem reporterConfidentialityDuty_negated_iff (c : ConfidentialityCase) :
    reporterConfidentialityDuty.expected c = .negated ↔ c.petitioner = .complainant := by
  cases c with
  | mk dept kind conf =>
    cases kind <;> simp [reporterConfidentialityDuty, LegalModel.literal]

/-- 未为举报人保密的违反状态。 -/
@[legal_model] def reporterConfidentialityBreach :
    LegalModel (ConfidentialityCase → FactStatus) :=
  LegalModel.literal art35p2
    "受理举报、投诉的行政主管部门为举报人保密。"
    "举报人且未保密时违反成立；投诉人（义务主体不符）或者已保密时否定；是否保密待核时待核。"
    (fun c => (match c.petitioner with
      | .reporter => FactStatus.established
      | .complainant => FactStatus.negated).and (FactStatus.not c.confidential))

theorem reporterConfidentialityBreach_iff (c : ConfidentialityCase) :
    (reporterConfidentialityBreach.expected c = .established ↔
      c.petitioner = .reporter ∧ c.confidential = .negated) ∧
    (reporterConfidentialityBreach.expected c = .negated ↔
      c.petitioner = .complainant ∨ c.confidential = .established) := by
  cases c with
  | mk dept kind conf =>
    cases kind <;> cases conf <;>
      simp [reporterConfidentialityBreach, LegalModel.literal,
        FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
        FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

/-- 第35条第二款第二句：按照国家有关规定对举报人给予奖励。 -/
@[legal_model] structure RewardCase where
  acceptingDepartment : Agency
  petitioner : PetitionerKind
  coveredByNationalProvisions : FactStatus
  rewarded : FactStatus
  deriving DecidableEq, Repr

/-- 奖励仅对举报人，且是否应予奖励须依国家有关规定核定；不自行设定条件、标准或当然获奖。 -/
@[legal_model] def reporterRewardDuty :
    LegalModel (RewardCase → FactStatus) :=
  LegalModel.literal art35p2
    "受理举报、投诉的行政主管部门按照国家有关规定对举报人给予奖励。"
    "原文主体为举报人；投诉人不在本句奖励主体措辞内。奖励条件、范围和标准均依国家有关规定由外部核定；不得自行编造或推定当然获奖。"
    (fun c => match c.petitioner with
      | .reporter => c.coveredByNationalProvisions
      | .complainant => .negated)
    (externalFacts := ["举报人是否符合国家规定的奖励条件"])

/-- 应奖励而未奖励的违反状态；国家规定条件待核时保持待核。 -/
@[legal_model] def reporterRewardBreach :
    LegalModel (RewardCase → FactStatus) :=
  LegalModel.literal art35p2
    "受理举报、投诉的行政主管部门按照国家有关规定对举报人给予奖励。"
    "举报人、国家规定奖励条件成立且未奖励时违反成立；投诉人、国家规定不适用或者已奖励时否定；条件或者奖励事实待核时待核。"
        (fun c => (match c.petitioner with
      | .reporter => c.coveredByNationalProvisions
      | .complainant => FactStatus.negated).and (FactStatus.not c.rewarded))

theorem reporterRewardDuty_iff (c : RewardCase) :
    (reporterRewardDuty.expected c = .established ↔
      c.petitioner = .reporter ∧ c.coveredByNationalProvisions = .established) ∧
    (reporterRewardDuty.expected c = .negated ↔
      c.petitioner = .complainant ∨ c.coveredByNationalProvisions = .negated) := by
  cases c with
  | mk dept kind cov rew =>
    cases kind <;> cases cov <;> simp [reporterRewardDuty, LegalModel.literal]

theorem reporterRewardBreach_iff (c : RewardCase) :
    (reporterRewardBreach.expected c = .established ↔
      c.petitioner = .reporter ∧
      c.coveredByNationalProvisions = .established ∧
      c.rewarded = .negated) ∧
    (reporterRewardBreach.expected c = .negated ↔
      c.petitioner = .complainant ∨
      c.coveredByNationalProvisions = .negated ∨
      c.rewarded = .established) := by
  cases c with
  | mk dept kind cov rew =>
    cases kind <;> cases cov <;> cases rew <;>
      simp [reporterRewardBreach, LegalModel.literal,
        FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
        FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

/-- 第35条六项规范内容彼此分离：公开渠道与安排人员可一成一败；告知、保密、奖励分别输出；
奖励条件不明时不得认定当然获奖。 -/
theorem six_items_separate :
    channelDisclosureCompliance.expected
        ⟨⟨.standardization, .province⟩, .established, .negated, .negated⟩ = .established ∧
    personnelAcceptanceCompliance.expected
        ⟨⟨.standardization, .province⟩, .negated⟩ = .negated ∧
    resultNotificationBreach.expected
        ⟨⟨.relevant, .stateCouncil⟩, .reporter, .established, .negated⟩ = .established ∧
    reporterConfidentialityBreach.expected
        ⟨⟨.relevant, .stateCouncil⟩, .complainant, .negated⟩ = .negated ∧
    reporterConfidentialityBreach.expected
        ⟨⟨.relevant, .stateCouncil⟩, .reporter, .negated⟩ = .established ∧
    reporterRewardDuty.expected
        ⟨⟨.relevant, .stateCouncil⟩, .reporter, .undetermined, .negated⟩ = .undetermined ∧
    reporterRewardDuty.expected
        ⟨⟨.relevant, .stateCouncil⟩, .complainant, .established, .negated⟩ = .negated := by
  decide


/-- 法源定位自检：七个主模型绑定 2017-11-04 版、对应条号与款号，防止条号或款号漂移。 -/
theorem source_provisions_exact :
    formulationGuidance.provision.edition = "2017-11-04" ∧
    formulationGuidance.provision.article = .ordinary 32 ∧
    formulationGuidance.provision.paragraph = "1" ∧
    consultationTrigger.provision.article = .ordinary 33 ∧
    consultationTrigger.provision.paragraph = "1" ∧
    art34Duty.provision.article = .ordinary 34 ∧
    art34Duty.provision.paragraph = "1" ∧
    reportRight.provision.article = .ordinary 35 ∧
    reportRight.provision.paragraph = "1" ∧
    channelDisclosureCompliance.provision.article = .ordinary 35 ∧
    channelDisclosureCompliance.provision.paragraph = "2" ∧
    revocationOfNumber.provision.article = .ordinary 40 ∧
    revocationOfNumber.provision.paragraph = "1" ∧
    sanctionForReview.provision.article = .ordinary 40 ∧
    sanctionForReview.provision.paragraph = "2" := by decide

/-! ## NormVerify 逐记录原文字符投影（只作原文对照，不替代上述法律模型） -/

@[legal_model, legal_non_action] inductive SupervisionNormClause where
  | art32p1
  | art33p1
  | art34p1
  | art35p1
  | art35p2a
  | art35p2b
  | art40p1
  | art40p2
  deriving DecidableEq, Repr

@[legal_model] def nvArt32p1Model : LegalModel (List SupervisionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_007", "2017-11-04"⟩ (.ordinary 32) "1"
    "县级以上人民政府标准化行政主管部门、有关行政主管部门依据法定职责,对标准的制定进行指导和监督，对标准的实施进行监督检查。").literalModel
    "第32条原文记录：两类部门依据法定职责对标准制定进行指导监督、对标准实施进行监督检查。"
    "仅核对第32条原文，规则见 `formulationGuidance` 与 `implementationInspection`。"
    [.art32p1]

@[legal_model] def nvArt32p1Mapping : LegalModel.EnumerationMapping nvArt32p1Model :=
  nvArt32p1Model.mapSingleExplicit
    "县级以上人民政府标准化行政主管部门、有关行政主管部门依据法定职责,对标准的制定进行指导和监督，对标准的实施进行监督检查"
    [.art32p1]

@[norm_projection] def nvArt32p1Projection : LegalModel.EnumerationProjection nvArt32p1Model :=
  nvArt32p1Mapping.statement .authority
    "县级以上人民政府标准化行政主管部门、有关行政主管部门"
    (decode := nvArt32p1Mapping.decodeExact
      "对标准的制定进行指导和监督，对标准的实施进行监督检查"
      "县级以上人民政府标准化行政主管部门、有关行政主管部门依据法定职责,对标准的制定进行指导和监督，对标准的实施进行监督检查")
    (prerequisites := ["依据法定职责"])

@[legal_model] def nvArt33p1Model : LegalModel (List SupervisionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_007", "2017-11-04"⟩ (.ordinary 33) "1"
    "国务院有关行政主管部门在标准制定、实施过程中出现争议的，由国务院标准化行政主管部门组织协商；协商不成的，由国务院标准化协调机制解决。").literalModel
    "第33条原文记录：国务院有关部门争议先由国务院标准化行政主管部门组织协商，协商不成由国务院标准化协调机制解决。"
    "仅核对第33条原文，规则见 `consultationTrigger` 与 `coordinationMechanismTrigger`。"
    [.art33p1]

@[legal_model] def nvArt33p1Mapping : LegalModel.EnumerationMapping nvArt33p1Model :=
  nvArt33p1Model.mapSingleExplicit
    "国务院有关行政主管部门在标准制定、实施过程中出现争议的，由国务院标准化行政主管部门组织协商；协商不成的，由国务院标准化协调机制解决"
    [.art33p1]

@[norm_projection] def nvArt33p1Projection : LegalModel.EnumerationProjection nvArt33p1Model :=
  nvArt33p1Mapping.statement .procedure "国务院标准化行政主管部门"
    (decode := nvArt33p1Mapping.decodeExact
      "组织协商解决国务院有关行政主管部门在标准制定、实施过程中出现的争议；协商不成的，由国务院标准化协调机制解决"
      "国务院有关行政主管部门在标准制定、实施过程中出现争议的，由国务院标准化行政主管部门组织协商；协商不成的，由国务院标准化协调机制解决")
    (prerequisites := ["国务院有关行政主管部门在标准制定、实施过程中出现争议"])

@[legal_model] def nvArt34p1Model : LegalModel (List SupervisionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_007", "2017-11-04"⟩ (.ordinary 34) "1"
    "国务院有关行政主管部门、设区的市级以上地方人民政府标准化行政主管部门未依照本法规定对标准进行编号、复审或者备案的，国务院标准化行政主管部门应当要求其说明情况，并限期改正。").literalModel
    "第34条原文记录：适格主体未依法编号、复审或者备案的，国务院标准化行政主管部门要求说明情况并限期改正。"
    "仅核对第34条原文，规则见 `art34Duty`。N 抽取将国务院标准化行政主管部门的职责标为 power 模态；模型本身保留“应当”义务语义。"
    [.art34p1]

@[legal_model] def nvArt34p1Mapping : LegalModel.EnumerationMapping nvArt34p1Model :=
  nvArt34p1Model.mapSingleExplicit
    "国务院有关行政主管部门、设区的市级以上地方人民政府标准化行政主管部门未依照本法规定对标准进行编号、复审或者备案的，国务院标准化行政主管部门应当要求其说明情况，并限期改正"
    [.art34p1]

@[norm_projection] def nvArt34p1Projection : LegalModel.EnumerationProjection nvArt34p1Model :=
  nvArt34p1Mapping.statement .authority "国务院标准化行政主管部门"
    (decode := nvArt34p1Mapping.decodeExact
      "要求未依照本法规定对标准进行编号、复审或者备案的部门说明情况，并限期改正"
      "国务院有关行政主管部门、设区的市级以上地方人民政府标准化行政主管部门未依照本法规定对标准进行编号、复审或者备案的，国务院标准化行政主管部门应当要求其说明情况，并限期改正")
    (prerequisites := ["国务院有关行政主管部门、设区的市级以上地方人民政府标准化行政主管部门未依照本法规定对标准进行编号、复审或者备案"])

@[legal_model] def nvArt35p1Model : LegalModel (List SupervisionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_007", "2017-11-04"⟩ (.ordinary 35) "1"
    "任何单位或者个人有权向标准化行政主管部门、有关行政主管部门举报、投诉违反本法规定的行为。").literalModel
    "第35条第一款原文记录：任何单位或者个人均有权举报、投诉违反本法的行为。"
    "仅核对第35条第一款原文，规则见 `reportRight`。"
    [.art35p1]

@[legal_model] def nvArt35p1Mapping : LegalModel.EnumerationMapping nvArt35p1Model :=
  nvArt35p1Model.mapSingleExplicit
    "任何单位或者个人有权向标准化行政主管部门、有关行政主管部门举报、投诉违反本法规定的行为"
    [.art35p1]

@[norm_projection] def nvArt35p1Projection : LegalModel.EnumerationProjection nvArt35p1Model :=
  nvArt35p1Mapping.statement .right "任何单位或者个人"
    (decode := nvArt35p1Mapping.decodeExact
      "向标准化行政主管部门、有关行政主管部门举报、投诉违反本法规定的行为"
      "任何单位或者个人有权向标准化行政主管部门、有关行政主管部门举报、投诉违反本法规定的行为")

@[legal_model] def nvArt35p2aModel : LegalModel (List SupervisionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_007", "2017-11-04"⟩ (.ordinary 35) "2"
    "标准化行政主管部门、有关行政主管部门应当向社会公开受理举报、投诉的电话、信箱或者电子邮件地址，并安排人员受理举报、投诉。").literalModel
    "第35条第二款第一句原文记录：公开受理渠道并安排人员受理举报、投诉。"
    "仅核对第35条第二款第一句原文，规则见 `channelDisclosureCompliance` 与 `personnelAcceptanceCompliance`。"
    [.art35p2a]

@[legal_model] def nvArt35p2aMapping : LegalModel.EnumerationMapping nvArt35p2aModel :=
  nvArt35p2aModel.mapSingleExplicit
    "标准化行政主管部门、有关行政主管部门应当向社会公开受理举报、投诉的电话、信箱或者电子邮件地址，并安排人员受理举报、投诉"
    [.art35p2a]

@[norm_projection] def nvArt35p2aProjection : LegalModel.EnumerationProjection nvArt35p2aModel :=
  nvArt35p2aMapping.statement .duty
    "标准化行政主管部门、有关行政主管部门"
    (decode := nvArt35p2aMapping.decodeExact
      "向社会公开受理举报、投诉的电话、信箱或者电子邮件地址，并安排人员受理举报、投诉"
      "标准化行政主管部门、有关行政主管部门应当向社会公开受理举报、投诉的电话、信箱或者电子邮件地址，并安排人员受理举报、投诉")

@[legal_model] def nvArt35p2bModel : LegalModel (List SupervisionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_007", "2017-11-04"⟩ (.ordinary 35) "2"
    "对实名举报人或者投诉人，受理举报、投诉的行政主管部门应当告知处理结果，为举报人保密，并按照国家有关规定对举报人给予奖励。").literalModel
    "第35条第二款第二句原文记录：对实名举报人或者投诉人告知处理结果、为举报人保密并依国家规定奖励。"
    "仅核对第35条第二款第二句原文，规则见 `resultNotificationDuty`、`reporterConfidentialityDuty` 与 `reporterRewardDuty`。"
    [.art35p2b]

@[legal_model] def nvArt35p2bMapping : LegalModel.EnumerationMapping nvArt35p2bModel :=
  nvArt35p2bModel.mapSingleExplicit
    "对实名举报人或者投诉人，受理举报、投诉的行政主管部门应当告知处理结果，为举报人保密，并按照国家有关规定对举报人给予奖励"
    [.art35p2b]

@[norm_projection] def nvArt35p2bProjection : LegalModel.EnumerationProjection nvArt35p2bModel :=
  nvArt35p2bMapping.statement .duty
    "受理举报、投诉的行政主管部门"
    (decode := nvArt35p2bMapping.decodeExact
      "告知处理结果，为举报人保密，并按照国家有关规定对举报人给予奖励"
      "对实名举报人或者投诉人，受理举报、投诉的行政主管部门应当告知处理结果，为举报人保密，并按照国家有关规定对举报人给予奖励")
    (prerequisites := ["实名举报人或者投诉人"])

@[legal_model] def nvArt40p1Model : LegalModel (List SupervisionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_007", "2017-11-04"⟩ (.ordinary 40) "1"
    "国务院有关行政主管部门、设区的市级以上地方人民政府标准化行政主管部门未依照本法规定对标准进行编号或者备案，又未依照本法第三十四条的规定改正的，由国务院标准化行政主管部门撤销相关标准编号或者公告废止未备案标准；对负有责任的领导人员和直接责任人员依法给予处分。").literalModel
    "第40条第一款原文记录：未编号或者备案且未依第34条改正的，撤销编号或者公告废止未备案标准并处分责任人员。"
    "仅核对第40条第一款原文，规则见 `revocationOfNumber`、`repealUnfiledStandard` 与 `sanctionForNumberingOrFiling`。"
    [.art40p1]

@[legal_model] def nvArt40p1Mapping : LegalModel.EnumerationMapping nvArt40p1Model :=
  nvArt40p1Model.mapSingleExplicit
    "国务院有关行政主管部门、设区的市级以上地方人民政府标准化行政主管部门未依照本法规定对标准进行编号或者备案，又未依照本法第三十四条的规定改正的，由国务院标准化行政主管部门撤销相关标准编号或者公告废止未备案标准；对负有责任的领导人员和直接责任人员依法给予处分"
    [.art40p1]

@[norm_projection] def nvArt40p1Projection : LegalModel.EnumerationProjection nvArt40p1Model :=
  nvArt40p1Mapping.statement .penalty
    "国务院有关行政主管部门、设区的市级以上地方人民政府标准化行政主管部门"
    (decode := nvArt40p1Mapping.decodeExact
      "由国务院标准化行政主管部门撤销相关标准编号或者公告废止未备案标准；对负有责任的领导人员和直接责任人员依法给予处分"
      "国务院有关行政主管部门、设区的市级以上地方人民政府标准化行政主管部门未依照本法规定对标准进行编号或者备案，又未依照本法第三十四条的规定改正的，由国务院标准化行政主管部门撤销相关标准编号或者公告废止未备案标准；对负有责任的领导人员和直接责任人员依法给予处分")
    (prerequisites := ["未依照本法规定对标准进行编号或者备案，又未依照本法第三十四条的规定改正"])

@[legal_model] def nvArt40p2Model : LegalModel (List SupervisionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_007", "2017-11-04"⟩ (.ordinary 40) "2"
    "国务院有关行政主管部门、设区的市级以上地方人民政府标准化行政主管部门未依照本法规定对其制定的标准进行复审，又未依照本法第三十四条的规定改正的，对负有责任的领导人员和直接责任人员依法给予处分。").literalModel
    "第40条第二款原文记录：未依法复审其制定的标准且未依第34条改正的，对责任人员给予处分。"
    "仅核对第40条第二款原文，规则见 `sanctionForReview`。"
    [.art40p2]

@[legal_model] def nvArt40p2Mapping : LegalModel.EnumerationMapping nvArt40p2Model :=
  nvArt40p2Model.mapSingleExplicit
    "国务院有关行政主管部门、设区的市级以上地方人民政府标准化行政主管部门未依照本法规定对其制定的标准进行复审，又未依照本法第三十四条的规定改正的，对负有责任的领导人员和直接责任人员依法给予处分"
    [.art40p2]

@[norm_projection] def nvArt40p2Projection : LegalModel.EnumerationProjection nvArt40p2Model :=
  nvArt40p2Mapping.statement .penalty
    "国务院有关行政主管部门、设区的市级以上地方人民政府标准化行政主管部门"
    (decode := nvArt40p2Mapping.decodeExact
      "对负有责任的领导人员和直接责任人员依法给予处分"
      "国务院有关行政主管部门、设区的市级以上地方人民政府标准化行政主管部门未依照本法规定对其制定的标准进行复审，又未依照本法第三十四条的规定改正的，对负有责任的领导人员和直接责任人员依法给予处分")
    (prerequisites := ["未依照本法规定对其制定的标准进行复审，又未依照本法第三十四条的规定改正"])

end CnLaw.Semantics.MarketDuties.StandardSupervisionAndRemedies
