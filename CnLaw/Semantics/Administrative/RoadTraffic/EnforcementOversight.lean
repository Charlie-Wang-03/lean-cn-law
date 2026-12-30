import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Administrative.RoadTraffic.EnforcementSafeguards
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国道路交通安全法》执法监督与轻微违法放行
2021-04-29 修正并施行。第82、84、85、87条。
https://jtgl.beijing.gov.cn/jgj/jgxx/flfg/fl/205308/index.html

依次核对缴库、层级监督、受理线索与放行。
每次核同一笔款、同一案件或同一监督事项。主体或场景不符、证据冲突时，
适用性输入分别取否或未定，均不作实体结论。否定只针对所问的条件或缺漏。
-/

namespace CnLaw.Semantics.Administrative.RoadTraffic.EnforcementOversight
open CnLaw CnLaw.Organization

open CnLaw.Semantics.RoadTraffic.EnforcementSafeguards

/-- 三值运算的适用域保护。仅在已确认适用时传回判断。 -/
@[legal_auxiliary "跨规则复用的三值输入保护，未确认适用时不投射内部结果"]
def withinScope (scope result : FactStatus) : FactStatus :=
  if scope = .established then result else .undetermined

/-- 两类款项均须全部上缴。 -/
@[legal_model, legal_non_action] inductive Receipt where
  /-- 收缴的罚款 -/
  | fine
  /-- 依法没收的违法所得 -/
  | proceeds
  deriving DecidableEq, Repr

@[legal_model] def receipts : LegalModel (List Receipt) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 82 "1"
       "收缴的罚款以及依法没收的违法所得，应当全部上缴国库。"
     methods := [.literal]
     conclusion := "两类款项均须全部上缴。"
     scopeNote := "只列本句所指类别，归类事实另核。" },
   [.fine, .proceeds]⟩

@[legal_model] def receiptsTerms : LegalModel.EnumerationMapping receipts :=
  { entries := [("收缴的罚款", [.fine]), ("依法没收的违法所得", [.proceeds])] }

/-- 同一笔款的应缴额与已入库额均为整数分。金额缺失、零基数或超额记账
不能证明本笔已足额缴库或尚有缺口，须核对归属及账目。 -/
@[legal_model] def treasury :
    LegalModel (Receipt → FactStatus → Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 82 "1"
       "收缴的罚款以及依法没收的违法所得，应当全部上缴国库。"
     methods := [.literal]
     conclusion := "对每一笔应缴款核对全额，少缴一分也有缺口。"
     assumptions := ["按分记账。零基数或超额记录转核账，不由账面异常推断违法。"]
     externalFacts := ["主体、款项归类、实际收缴或依法没收的金额、归属本笔的入库额。"]
     scopeNote := "只查交管部门本笔缴库缺口，不判断收缴权限或缴款期限。" },
   fun kind inScope due paid => withinScope inScope <|
     match due, paid with
     | some d, some p =>
       if kind ∈ receipts.expected ∧ 0 < d ∧ p ≤ d then .ofBool (decide (p < d))
       else .undetermined
     | _, _ => .undetermined⟩

/-- 肯定和否定的完整判据，覆盖零分、一分和任意金额。 -/
theorem traffic_treasury_shortfall (k : Receipt) (s : FactStatus) (d p : Nat) :
    (treasury.expected k s (some d) (some p) = .established ↔
      s = .established ∧ p < d) ∧
    (treasury.expected k s (some d) (some p) = .negated ↔
      s = .established ∧ 0 < d ∧ p = d) := by
  cases k <;> cases s <;> simp [treasury, receipts, withinScope] <;>
    split <;> simp [FactStatus.ofBool] <;> (try split) <;> simp_all <;> omega

/-- 缺任一金额均不能以零补齐。 -/
theorem traffic_treasury_missing (k : Receipt) (s : FactStatus) (v : Option Nat) :
    treasury.expected k s none v = .undetermined ∧
    treasury.expected k s v none = .undetermined := by
  cases s <;> cases v <;> constructor <;> rfl

/-- 对任一正应缴额，少一分、有足额凭据和多记一分的结果各异。 -/
theorem traffic_treasury_cent (k : Receipt) (n : Nat) :
    treasury.expected k .established (some (n + 1)) (some n) = .established ∧
    treasury.expected k .established (some (n + 1)) (some (n + 1)) = .negated ∧
    treasury.expected k .established (some (n + 1)) (some (n + 2)) = .undetermined := by
  cases k <;> simp [treasury, receipts, withinScope, FactStatus.ofBool]

@[legal_model] def supervision : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 84 "3"
       "上级公安机关交通管理部门应当对下级公安机关交通管理部门的执法活动进行监督。"
     methods := [.literal]
     conclusion := "上级对下级的执法活动负监督义务，履行不消灭原来的义务。"
     externalFacts := ["双方为有上下级关系的交管部门、事项属下级执法活动、是否已经监督。"]
     scopeNote := "仅查交管部门上下级监督，不处理其他机关职权。" },
   fun hierarchy enforcement supervised =>
     let duty := withinScope hierarchy enforcement
     (duty, withinScope hierarchy (enforcement.and supervised.not))⟩

/-- 输出依次为监督义务与该义务已触发而未履行。 -/
theorem traffic_supervision_duty (h e s : FactStatus) :
    supervision.expected h e s =
      if h ≠ .established then (.undetermined, .undetermined)
      else (e, if e = .negated ∨ s = .established then .negated
               else if e = .established ∧ s = .negated then .established else .undetermined) := by
  cases h <;> cases e <;> cases s <;> decide

@[legal_model] def investigation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 85 "2"
       "收到检举、控告的机关，应当依据职责及时查处。"
     methods := [.literal]
     conclusion := "收到相应线索与职责范围共同确定该机关及时查处的义务。"
     externalFacts := ["是否为机关且线索属本款类别、是否收到检举、是否收到控告、事项是否属其查处职责。"]
     scopeNote := "仅核本句查处义务，不推定指控属实，也不排除转送等其他义务。" },
   fun body report accusation remit =>
     -- 先取职责成立时的收件判断，再代入实际职责证据。
     withinScope body ((complaint.expected .established report accusation).and remit)⟩

/-- 把职责作为必要条件，可区分明确无职责与职责待查。 -/
theorem traffic_complaint_remit (s r a d : FactStatus) :
    investigation.expected s r a d =
      if s = .established then (r.or a).and d else .undetermined := by
  cases s <;> rfl

example : complaint.expected .negated .established .negated = .undetermined ∧
    investigation.expected .established .established .negated .negated = .negated ∧
    investigation.expected .established .established .negated .undetermined = .undetermined := by decide

/-- 沿用纠正义务中的违法判断，与轻微及未影响通行合取。 -/
@[legal_model] def release : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 87 "2"
       "对于情节轻微，未影响道路通行的，指出违法行为，给予口头警告后放行。"
     methods := [.literal]
     conclusion := "情节轻微与未影响通行须同时成立，才进入指出违法、口头警告后放行的程序。"
     externalFacts := ["主体、违法事实、情节轻微与否、通行是否受到影响。"]
     supporting := [⟨correction.reading.source, .relatedProvision, "沿用第一款主体及违法行为范围。"⟩]
     scopeNote := "输出为本句程序的适用性，违法作为必要条件而非判断前提，不推断其他处罚。" },
   fun actor violation minor affected =>
     withinScope actor ((correction.expected actor violation).and (minor.and affected.not))⟩

/-- 证明程序适用和明确不适用的边界，缺证时不能推定未影响通行。 -/
theorem traffic_release_route (a v m i : FactStatus) :
    (release.expected a v m i = .established ↔
      a = .established ∧ v = .established ∧ m = .established ∧ i = .negated) ∧
    (release.expected a v m i = .negated ↔
      a = .established ∧ (v = .negated ∨ m = .negated ∨ i = .established)) := by
  cases a <;> cases v <;> cases m <;> cases i <;> decide

example : (releaseCheck.expected .established .undetermined .negated .negated
      .undetermined .undetermined).1 = .undetermined ∧
    release.expected .established .undetermined .negated .negated = .negated ∧
    release.expected .established .undetermined .established .negated = .undetermined := by decide

example : supervision.expected .established .established .established =
    (.established, .negated) := rfl
example : treasury.expected .fine .established (some 1) (some 0) = .established := rfl

-- 依正文顺序同时锁定主引和辅引位置。
example :
    let loc := fun s : LawSource.SourceText => (s.provision.article, s.provision.paragraph)
    let positions := fun r : Interpretation.Reading LawSource.SourceText =>
      (loc r.source, r.supporting.map (fun e => loc e.source))
    [positions receipts.reading,
     positions treasury.reading,
     positions supervision.reading, positions investigation.reading, positions release.reading] =
    [((82, "1"), []), ((82, "1"), []), ((84, "3"), []), ((85, "2"), []),
     ((87, "2"), [(87, "1")])] := by rfl

/-! ### 第82条　依法罚款须依适用规范分离决定与收缴，两类收入须全额入库。
罚缴分离的法定例外由有关法律、行政法规另核，未知时不推定。缴库逐笔核实，与分离例外无关。
以下枚举为核对问题。结果按款项顺序排列，未提供的事实保留待核。 -/

@[legal_model] structure FineAccountingFacts where
  trafficAuthority : FactStatus := .undetermined
  lawfulFine : FactStatus := .undetermined
  exception : FactStatus := .undetermined
  separated : FactStatus := .undetermined
  kind : Option Receipt := none
  inScope : FactStatus := .undetermined
  due : Option Nat := none
  paid : Option Nat := none

@[legal_model, legal_non_action] inductive FineAccountingPoint where
  | separationDue
  | combinedBreach
  | treasuryGap
  deriving DecidableEq, Repr

@[legal_model] def fineAccountingP1 : LegalModel (List FineAccountingPoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 82) "1"
    "公安机关交通管理部门依法实施罚款的行政处罚，应当依照有关法律、行政法规的规定，实施罚款决定与罚款收缴分离；收缴的罚款以及依法没收的违法所得，应当全部上缴国库。").literalModel
    "依法罚款须依适用规范分离决定与收缴，两类收入须全额入库。" "第82条第1款，问题顺序对应下列结果。"
    [.separationDue, .combinedBreach, .treasuryGap]

@[legal_model] def fineAccountingP1Terms : LegalModel.EnumerationMapping fineAccountingP1 :=
  fineAccountingP1.mapSingle
    "公安机关交通管理部门依法实施罚款的行政处罚，应当依照有关法律、行政法规的规定，实施罚款决定与罚款收缴分离；收缴的罚款以及依法没收的违法所得，应当全部上缴国库。"

@[legal_model] def fineAccounting : LegalModel (FineAccountingFacts → List FactStatus) :=
  ⟨{ source := fineAccountingP1.reading.source
     methods := [.literal]
     supporting := []
     conclusion := "依法罚款须依适用规范分离决定与收缴，两类收入须全额入库。"
     scopeNote := "罚缴分离的法定例外由有关法律、行政法规另核，未知时不推定。缴库逐笔核实，与分离例外无关。" },
   fun x =>
     let duty := (x.trafficAuthority.and x.lawfulFine).and x.exception.not
     let gap := match x.kind with
       | some k => treasury.expected k x.inScope x.due x.paid
       | none => .undetermined
     (fineAccountingP1.expected).map fun
       | .separationDue => duty
       | .combinedBreach => duty.and x.separated.not
       | .treasuryGap => gap⟩

theorem fine_accounting_results (x : FineAccountingFacts) :
    fineAccounting.expected x =
      let duty := (x.trafficAuthority.and x.lawfulFine).and x.exception.not
      let gap := match x.kind with
        | some k => treasury.expected k x.inScope x.due x.paid
        | none => .undetermined
      [duty,
       duty.and x.separated.not,
       gap] := by rfl

example : (fineAccounting.expected {
    trafficAuthority := .established,
    lawfulFine := .established,
    exception := .negated,
    separated := .negated})[1]? =
    some .established := by decide
example : (fineAccounting.expected {
    trafficAuthority := .established,
    lawfulFine := .established,
    exception := .established,
    separated := .negated})[1]? =
    some .negated := by decide
example : (fineAccounting.expected {
    trafficAuthority := .established,
    lawfulFine := .established,
    separated := .negated})[1]? =
    some .undetermined := by decide
example : (fineAccounting.expected {kind := some .proceeds, inScope := .established, due := some 5, paid := some 4})[2]? =
    some .established := by decide

example :
    [fineAccountingP1.reading].map
      (fun r => (r.source.provision.article, r.source.provision.paragraph)) =
    [(82, "1")] := rfl

/-! ### 第84条　区分接受行政监察、公安督察和上下级交管监督。
前两款对象为交管部门或其交通警察。行政监察机关依法实施监督时核接受义务。公安机关督察部门依法监督的事项可单涉执行法律、法规或遵守纪律。
以下枚举为核对问题。结果按款项顺序排列，未提供的事实保留待核。 -/

@[legal_model] structure OversightChannelsFacts where
  department : FactStatus := .undetermined
  officer : FactStatus := .undetermined
  enforcement : FactStatus := .undetermined
  lawfulAdministrativeSupervision : FactStatus := .undetermined
  accepted : FactStatus := .undetermined
  policeInspector : FactStatus := .undetermined
  law : FactStatus := .undetermined
  regulations : FactStatus := .undetermined
  discipline : FactStatus := .undetermined
  hierarchy : FactStatus := .undetermined
  lowerEnforcement : FactStatus := .undetermined
  supervised : FactStatus := .undetermined

@[legal_model, legal_non_action] inductive OversightChannelsPoint where
  | acceptanceDue
  | refusal
  | inspectionDue
  | hierarchyDuty
  | hierarchyGap
  deriving DecidableEq, Repr

@[legal_model] def oversightChannelsP1 : LegalModel (List OversightChannelsPoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 84) "1"
    "公安机关交通管理部门及其交通警察的行政执法活动，应当接受行政监察机关依法实施的监督。").literalModel
    "区分接受行政监察、公安督察和上下级交管监督。" "第84条第1款，问题顺序对应下列结果。"
    [.acceptanceDue, .refusal]

@[legal_model] def oversightChannelsP1Terms : LegalModel.EnumerationMapping oversightChannelsP1 :=
  oversightChannelsP1.mapSingle
    "公安机关交通管理部门及其交通警察的行政执法活动，应当接受行政监察机关依法实施的监督。"

@[legal_model] def oversightChannelsP2 : LegalModel (List OversightChannelsPoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 84) "2"
    "公安机关督察部门应当对公安机关交通管理部门及其交通警察执行法律、法规和遵守纪律的情况依法进行监督。").literalModel
    "区分接受行政监察、公安督察和上下级交管监督。" "第84条第2款，问题顺序对应下列结果。"
    [.inspectionDue]

@[legal_model] def oversightChannelsP2Terms : LegalModel.EnumerationMapping oversightChannelsP2 :=
  oversightChannelsP2.mapSingle
    "公安机关督察部门应当对公安机关交通管理部门及其交通警察执行法律、法规和遵守纪律的情况依法进行监督。"

@[legal_model] def oversightChannelsP3 : LegalModel (List OversightChannelsPoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 84) "3"
    "上级公安机关交通管理部门应当对下级公安机关交通管理部门的执法活动进行监督。").literalModel
    "区分接受行政监察、公安督察和上下级交管监督。" "第84条第3款，问题顺序对应下列结果。"
    [.hierarchyDuty, .hierarchyGap]

@[legal_model] def oversightChannelsP3Terms : LegalModel.EnumerationMapping oversightChannelsP3 :=
  oversightChannelsP3.mapSingle
    "上级公安机关交通管理部门应当对下级公安机关交通管理部门的执法活动进行监督。"

@[legal_model] def oversightChannels : LegalModel (OversightChannelsFacts → List FactStatus) :=
  ⟨{ source := oversightChannelsP1.reading.source
     methods := [.literal]
     supporting := [⟨oversightChannelsP2.reading.source, .relatedProvision, "同条配套条件及效果。"⟩,
       ⟨oversightChannelsP3.reading.source, .relatedProvision, "同条配套条件及效果。"⟩]
     conclusion := "区分接受行政监察、公安督察和上下级交管监督。"
     scopeNote := "前两款对象为交管部门或其交通警察。行政监察机关依法实施监督时核接受义务。公安机关督察部门依法监督的事项可单涉执行法律、法规或遵守纪律。" },
   fun x =>
     let subject := x.department.or x.officer
     let acceptance := (subject.and x.enforcement).and x.lawfulAdministrativeSupervision
     let higher := supervision.expected x.hierarchy x.lowerEnforcement x.supervised
     (oversightChannelsP1.expected ++
      oversightChannelsP2.expected ++
      oversightChannelsP3.expected).map fun
       | .acceptanceDue => acceptance
       | .refusal => acceptance.and x.accepted.not
       | .inspectionDue => (x.policeInspector.and subject).and (x.law.or (x.regulations.or x.discipline))
       | .hierarchyDuty => higher.1
       | .hierarchyGap => higher.2⟩

theorem oversight_channels_results (x : OversightChannelsFacts) :
    oversightChannels.expected x =
      let subject := x.department.or x.officer
      let acceptance := (subject.and x.enforcement).and x.lawfulAdministrativeSupervision
      let higher := supervision.expected x.hierarchy x.lowerEnforcement x.supervised
      [acceptance,
       acceptance.and x.accepted.not,
       (x.policeInspector.and subject).and (x.law.or (x.regulations.or x.discipline)),
       higher.1,
       higher.2] := by rfl

example : (oversightChannels.expected {
    officer := .established,
    enforcement := .established,
    lawfulAdministrativeSupervision := .established,
    accepted := .negated})[1]? =
    some .established := by decide
example : (oversightChannels.expected {
    officer := .established,
    enforcement := .established,
    lawfulAdministrativeSupervision := .negated,
    accepted := .negated})[1]? =
    some .negated := by decide
example : (oversightChannels.expected {
    department := .established,
    policeInspector := .established,
    discipline := .established})[2]? =
    some .established := by decide
example : (oversightChannels.expected {
    department := .established,
    policeInspector := .negated,
    discipline := .established})[2]? =
    some .negated := by decide

example :
    [oversightChannelsP1.reading,
     oversightChannelsP2.reading,
     oversightChannelsP3.reading].map
      (fun r => (r.source.provision.article, r.source.provision.paragraph)) =
    [(84, "1"), (84, "2"), (84, "3")] := rfl

/-! ### 第85条　执行职务应接受社会和公民监督，检举控告权与收件查处分开。
检举、控告均可针对不严格执法或违法违纪。收件输入限本款线索，不要求先查实。及时性由外部核定。
以下枚举为核对问题。结果按款项顺序排列，未提供的事实保留待核。 -/

@[legal_model] structure PublicOversightFacts where
  department : FactStatus := .undetermined
  officer : FactStatus := .undetermined
  onDuty : FactStatus := .undetermined
  publicWatch : FactStatus := .undetermined
  citizenWatch : FactStatus := .undetermined
  accepted : FactStatus := .undetermined
  unit : FactStatus := .undetermined
  person : FactStatus := .undetermined
  lax : FactStatus := .undetermined
  unlawful : FactStatus := .undetermined
  indiscipline : FactStatus := .undetermined
  body : FactStatus := .undetermined
  report : FactStatus := .undetermined
  accusation : FactStatus := .undetermined
  remit : FactStatus := .undetermined
  timely : FactStatus := .undetermined

@[legal_model, legal_non_action] inductive PublicOversightPoint where
  | acceptanceDue
  | acceptanceGap
  | reportRight
  | investigateDue
  | delay
  deriving DecidableEq, Repr

@[legal_model] def publicOversightP1 : LegalModel (List PublicOversightPoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 85) "1"
    "公安机关交通管理部门及其交通警察执行职务，应当自觉接受社会和公民的监督。").literalModel
    "执行职务应接受社会和公民监督，检举控告权与收件查处分开。" "第85条第1款，问题顺序对应下列结果。"
    [.acceptanceDue, .acceptanceGap]

@[legal_model] def publicOversightP1Terms : LegalModel.EnumerationMapping publicOversightP1 :=
  publicOversightP1.mapSingle
    "公安机关交通管理部门及其交通警察执行职务，应当自觉接受社会和公民的监督。"

@[legal_model] def publicOversightP2 : LegalModel (List PublicOversightPoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 85) "2"
    "任何单位和个人都有权对公安机关交通管理部门及其交通警察不严格执法以及违法违纪行为进行检举、控告。收到检举、控告的机关，应当依据职责及时查处。").literalModel
    "执行职务应接受社会和公民监督，检举控告权与收件查处分开。" "第85条第2款，问题顺序对应下列结果。"
    [.reportRight, .investigateDue, .delay]

@[legal_model] def publicOversightP2Terms : LegalModel.EnumerationMapping publicOversightP2 :=
  publicOversightP2.mapSingle
    "任何单位和个人都有权对公安机关交通管理部门及其交通警察不严格执法以及违法违纪行为进行检举、控告。收到检举、控告的机关，应当依据职责及时查处。"

@[legal_model] def publicOversight : LegalModel (PublicOversightFacts → List FactStatus) :=
  ⟨{ source := publicOversightP1.reading.source
     methods := [.literal]
     supporting := [⟨publicOversightP2.reading.source, .relatedProvision, "同条配套条件及效果。"⟩]
     conclusion := "执行职务应接受社会和公民监督，检举控告权与收件查处分开。"
     scopeNote := "检举、控告均可针对不严格执法或违法违纪。收件输入限本款线索，不要求先查实。及时性由外部核定。" },
   fun x =>
     let subject := x.department.or x.officer
     let duty := (subject.and x.onDuty).and (x.publicWatch.or x.citizenWatch)
     let handle := investigation.expected x.body x.report x.accusation x.remit
     (publicOversightP1.expected ++
      publicOversightP2.expected).map fun
       | .acceptanceDue => duty
       | .acceptanceGap => duty.and x.accepted.not
       | .reportRight => (x.unit.or x.person).and (subject.and (x.lax.or (x.unlawful.or x.indiscipline)))
       | .investigateDue => handle
       | .delay => handle.and x.timely.not⟩

theorem public_oversight_results (x : PublicOversightFacts) :
    publicOversight.expected x =
      let subject := x.department.or x.officer
      let duty := (subject.and x.onDuty).and (x.publicWatch.or x.citizenWatch)
      let handle := investigation.expected x.body x.report x.accusation x.remit
      [duty,
       duty.and x.accepted.not,
       (x.unit.or x.person).and (subject.and (x.lax.or (x.unlawful.or x.indiscipline))),
       handle,
       handle.and x.timely.not] := by rfl

example : (publicOversight.expected {
    officer := .established,
    onDuty := .established,
    citizenWatch := .established,
    accepted := .negated})[1]? =
    some .established := by decide
example : (publicOversight.expected {person := .established, department := .established, lax := .established})[2]? =
    some .established := by decide
example : (publicOversight.expected {
    person := .established,
    department := .established,
    lax := .negated,
    unlawful := .negated,
    indiscipline := .negated})[2]? =
    some .negated := by decide
example : (publicOversight.expected {
    body := .established,
    accusation := .established,
    remit := .established,
    timely := .negated})[4]? =
    some .established := by decide

example :
    [publicOversightP1.reading,
     publicOversightP2.reading].map
      (fun r => (r.source.provision.article, r.source.provision.paragraph)) =
    [(85, "1"), (85, "2")] := rfl

/-! ### 第87条　违法触发及时纠正和依法处罚，轻微未影响通行时另核放行前步骤。
主体限交管部门及其交通警察。处罚核事实和本法依据，轻微程序中的口头警告计入，不要求另罚。放行前指出违法与口头警告沿用主干判断。
以下枚举为核对问题。结果按款项顺序排列，未提供的事实保留待核。 -/

@[legal_model] structure ViolationResponseFacts where
  actor : FactStatus := .undetermined
  violation : FactStatus := .undetermined
  timelyCorrection : FactStatus := .undetermined
  sanctioned : FactStatus := .undetermined
  factual : FactStatus := .undetermined
  statutory : FactStatus := .undetermined
  minor : FactStatus := .undetermined
  affected : FactStatus := .undetermined
  pointed : FactStatus := .undetermined
  warned : FactStatus := .undetermined
  released : FactStatus := .undetermined

@[legal_model, legal_non_action] inductive ViolationResponsePoint where
  | correctionGap
  | penaltyDue
  | penaltyGap
  | releaseRoute
  | ready
  | releaseGap
  deriving DecidableEq, Repr

@[legal_model] def violationResponseP1 : LegalModel (List ViolationResponsePoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 87) "1"
    "公安机关交通管理部门及其交通警察对道路交通安全违法行为，应当及时纠正。").literalModel
    "违法触发及时纠正和依法处罚，轻微未影响通行时另核放行前步骤。" "第87条第1款，问题顺序对应下列结果。"
    [.correctionGap]

@[legal_model] def violationResponseP1Terms : LegalModel.EnumerationMapping violationResponseP1 :=
  violationResponseP1.mapSingle
    "公安机关交通管理部门及其交通警察对道路交通安全违法行为，应当及时纠正。"

@[legal_model] def violationResponseP2 : LegalModel (List ViolationResponsePoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 87) "2"
    "公安机关交通管理部门及其交通警察应当依据事实和本法的有关规定对道路交通安全违法行为予以处罚。对于情节轻微，未影响道路通行的，指出违法行为，给予口头警告后放行。").literalModel
    "违法触发及时纠正和依法处罚，轻微未影响通行时另核放行前步骤。" "第87条第2款，问题顺序对应下列结果。"
    [.penaltyDue, .penaltyGap, .releaseRoute, .ready, .releaseGap]

@[legal_model] def violationResponseP2Terms : LegalModel.EnumerationMapping violationResponseP2 :=
  violationResponseP2.mapSingle
    "公安机关交通管理部门及其交通警察应当依据事实和本法的有关规定对道路交通安全违法行为予以处罚。对于情节轻微，未影响道路通行的，指出违法行为，给予口头警告后放行。"

@[legal_model] def violationResponse : LegalModel (ViolationResponseFacts → List FactStatus) :=
  ⟨{ source := violationResponseP1.reading.source
     methods := [.literal]
     supporting := [⟨violationResponseP2.reading.source, .relatedProvision, "同条配套条件及效果。"⟩]
     conclusion := "违法触发及时纠正和依法处罚，轻微未影响通行时另核放行前步骤。"
     scopeNote := "主体限交管部门及其交通警察。处罚核事实和本法依据，轻微程序中的口头警告计入，不要求另罚。放行前指出违法与口头警告沿用主干判断。" },
   fun x =>
     let duty := correction.expected x.actor x.violation
     let route := release.expected x.actor x.violation x.minor x.affected
     let prerequisites := (releaseCheck.expected x.actor x.violation x.minor x.affected
       x.pointed x.warned).2
     (violationResponseP1.expected ++
      violationResponseP2.expected).map fun
       | .correctionGap => duty.and x.timelyCorrection.not
       | .penaltyDue => duty
       | .penaltyGap => duty.and (x.sanctioned.and (x.factual.and x.statutory)).not
       | .releaseRoute => route
       | .ready => prerequisites
       | .releaseGap => route.and (prerequisites.and x.released).not⟩

theorem violation_response_results (x : ViolationResponseFacts) :
    violationResponse.expected x =
      let duty := correction.expected x.actor x.violation
      let route := release.expected x.actor x.violation x.minor x.affected
      let prerequisites := (releaseCheck.expected x.actor x.violation x.minor x.affected
        x.pointed x.warned).2
      [duty.and x.timelyCorrection.not,
       duty,
       duty.and (x.sanctioned.and (x.factual.and x.statutory)).not,
       route,
       prerequisites,
       route.and (prerequisites.and x.released).not] := by rfl

example : (violationResponse.expected {actor := .established, violation := .established, timelyCorrection := .negated})[0]? =
    some .established := by decide
example : (violationResponse.expected {
    actor := .established,
    violation := .established,
    sanctioned := .established,
    statutory := .negated})[2]? =
    some .established := by decide
example : (violationResponse.expected {
    actor := .established,
    violation := .established,
    minor := .established,
    affected := .negated,
    pointed := .established,
    warned := .negated})[4]? =
    some .negated := by decide
example : (violationResponse.expected {
    actor := .established,
    violation := .established,
    minor := .established,
    affected := .negated,
    pointed := .established,
    warned := .established})[4]? =
    some .established := by decide

example :
    [violationResponseP1.reading,
     violationResponseP2.reading].map
      (fun r => (r.source.provision.article, r.source.provision.paragraph)) =
    [(87, "1"), (87, "2")] := rfl

end CnLaw.Semantics.Administrative.RoadTraffic.EnforcementOversight
