import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国证券法》证券上市与交易报告
2019-12-28 修订公布，2020-03-01 施行。第45至49条、第61条。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_725883cb6dda4fdf965a3d14358e279f.html

先区分程序化交易的报告和安全要求，再查上市手续、终止决定及复核，
最后核对发现禁止交易后的报告。每次只查同一事项，事实冲突的单项输入待核。
成立、否定、未定均针对所查要件或缺漏，不推断处罚。
-/

namespace CnLaw.Semantics.CivilCommercial.Securities.ListingReview
open CnLaw CnLaw.Organization

/-- 依次输出程序化交易义务触发、未向交易所报告、不符合监管规定、影响任一保护对象。 -/
@[legal_model] def programChecks :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 45 "1"
       "通过计算机程序自动生成或者下达交易指令进行程序化交易的，应当符合国务院证券监督管理机构的规定，并向证券交易所报告，不得影响证券交易所系统安全或者正常交易秩序。"
     methods := [.literal]
     conclusion := "自动生成或自动下达任一方式即触发。报告不能替代遵守规定，也不能抵消对系统安全或正常交易秩序的影响。"
     scopeNote := "限实际进行交易的指令，报告对象为证券交易所。"
     externalFacts := ["计算机程序自动生成、自动下达、已报告、符合监管规定、影响系统安全、影响正常交易秩序。"] },
   fun generate send report conforms securityImpact disorder =>
     let duty := generate.or send
     (duty, duty.and report.not, duty.and conforms.not, duty.and (securityImpact.or disorder))⟩

theorem program_report_trigger (g s r c u d : FactStatus) :
    (programChecks.expected g s r c u d).1 =
      (if g = .established ∨ s = .established then .established
       else if g = .negated ∧ s = .negated then .negated else .undetermined) := by
  cases g <;> cases s <;> rfl

/-- 任一方式已证实时，分别保留另外三项检查的结果。 -/
theorem program_independent_breaches (g s r c u d : FactStatus)
    (h : g = .established ∨ s = .established) :
    (programChecks.expected g s r c u d).2 = (r.not, c.not, u.or d) := by
  have hd : g.or s = .established := by cases g <;> cases s <;> simp_all <;> rfl
  change (FactStatus.and (g.or s) r.not, (g.or s).and c.not, (g.or s).and (u.or d)) = _
  simp only [hd, FactStatus.established_and]

theorem program_trigger_pending (g s r c u d : FactStatus)
    (h : g.or s = .undetermined) :
    (programChecks.expected g s r c u d).2 =
      (if r = .established then .negated else .undetermined,
       if c = .established then .negated else .undetermined,
       if u = .negated ∧ d = .negated then .negated else .undetermined) := by
  change ((g.or s).and r.not, (g.or s).and c.not, (g.or s).and (u.or d)) = _
  rw [h]
  cases r <;> cases c <;> cases u <;> cases d <;> rfl

example : programChecks.expected .negated .established .established .undetermined
    .negated .established = (.established, .negated, .undetermined, .established) := rfl

/-- 指令由人工生成并下达时，无论其余四项事实如何，第45条的三类违反均不成立。 -/
theorem program_manual_no_breaches (report conforms securityImpact disorder : FactStatus) :
    programChecks.expected .negated .negated report conforms securityImpact disorder =
      (.negated, .negated, .negated, .negated) := rfl

-- 纯人工指令未报告。若未触发时直接取报告事实的否定，第二项会误判为成立。
example : programChecks.expected .negated .negated .negated .established
    .negated .negated = (.negated, .negated, .negated, .negated) := rfl

-- 同理，直接取合规事实的否定会误报第三项，直接取两种影响的析取会误报第四项。
example : programChecks.expected .negated .negated .established .negated
    .negated .negated = (.negated, .negated, .negated, .negated) := rfl

example : programChecks.expected .negated .negated .established .established
    .established .negated = (.negated, .negated, .negated, .negated) := rfl

/-- 对一般上市申请，分开检查手续齐备和连同上市条件一起满足。 -/
@[legal_model] def listingFile :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 46 "1"
       "申请证券上市交易，应当向证券交易所提出申请，由证券交易所依法审核同意，并由双方签订上市协议。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_03_013", "2020-03-01"⟩ 47 "1"
       "申请证券上市交易，应当符合证券交易所上市规则规定的上市条件。", .relatedProvision, "另须符合上市条件。"⟩]
     conclusion := "向交易所申请、交易所依法审核同意、双方签约均须核实。手续齐备仍须另查适用上市规则。"
     scopeNote := "只查各环节是否具备，不判上市生效时点或倒序办理的效力。政府债券另查。"
     externalFacts := ["向交易所申请、交易所依法审核同意、双方签订上市协议、符合交易所上市条件。"] },
   fun applied approved signed eligible =>
     let steps := applied.and (approved.and signed)
     (steps, steps.and eligible)⟩

theorem exchange_listing_steps (a b s e : FactStatus) :
    (listingFile.expected a b s e).1 =
      (if .negated ∈ [a,b,s] then .negated
       else if [a,b,s] = [.established,.established,.established] then .established
       else .undetermined) := by
  cases a <;> cases b <;> cases s <;> rfl

theorem exchange_listing_joint_test (a b s e : FactStatus) :
    (listingFile.expected a b s e).2 =
      (if .negated ∈ [a,b,s,e] then .negated
       else if [a,b,s,e] = [.established,.established,.established,.established]
       then .established else .undetermined) := by
  cases a <;> cases b <;> cases s <;> cases e <;> rfl

/-- 政府债券。区分安排依据和依决定安排的实际履行。 -/
@[legal_model] def bondArrangement :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 46 "2"
       "证券交易所根据国务院授权的部门的决定安排政府债券上市交易。"
     methods := [.literal]
     conclusion := "须有国务院授权及该部门的决定，另查交易所是否依决定安排。"
     scopeNote := "仅查政府债券的这项安排依据，不推出一般手续一概免除。"
     externalFacts := ["作决定部门获国务院授权、该部门已决定、交易所安排与决定相符。"] },
   fun authorized decided implemented =>
     let basis := authorized.and decided
     (basis, if basis = .established then implemented else .undetermined)⟩

theorem exchange_bond_authority (a d i : FactStatus) :
    bondArrangement.expected a d i =
      (if a = .established ∧ d = .established then (.established, i)
       else if a = .negated ∨ d = .negated then (.negated, .undetermined)
       else (.undetermined, .undetermined)) := by
  cases a <;> cases d <;> rfl

/-- 交易所上市条件明列的发行人事项。 -/
@[legal_model, legal_non_action] inductive Criterion where
  | operatingYears | finances | minimumPublicRatio | governance | integrity
  deriving DecidableEq

@[legal_model] def criteria : LegalModel (List Criterion) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 47 "2"
       "证券交易所上市规则规定的上市条件，应当对发行人的经营年限、财务状况、最低公开发行比例和公司治理、诚信记录等提出要求。"
     methods := [.literal]
     conclusion := "逐项核查规则是否提出要求，等字保留其他事项。"
     scopeNote := "仅查明列事项，不设具体比例或年限。" },
   [.operatingYears, .finances, .minimumPublicRatio, .governance, .integrity]⟩

@[legal_model] def criterionTerms : LegalModel.EnumerationMapping criteria where
  entries := [("经营年限", [.operatingYears]), ("财务状况", [.finances]),
    ("最低公开发行比例", [.minimumPublicRatio]), ("公司治理", [.governance]), ("诚信记录", [.integrity])]

@[legal_model] def ruleContent : LegalModel ((Criterion → FactStatus) → FactStatus) :=
  ⟨{ source := criteria.reading.source
     methods := [.literal]
     conclusion := "明列事项缺少任一项即不齐备。"
     scopeNote := "不据此判定发行人符合条件。"
     externalFacts := ["交易所上市规则是否对各事项提出要求。"] },
   fun f => FactStatus.all (criteria.expected.map f)⟩

theorem exchange_criteria_complete (f : Criterion → FactStatus) :
    ruleContent.expected f = .established ↔ ∀ k, f k = .established := by
  change FactStatus.all (criteria.expected.map f) = _ ↔ _
  rw [FactStatus.all_eq_established_iff]
  constructor
  · intro h k
    exact h _ (List.mem_map.mpr ⟨k, by cases k <;> decide, rfl⟩)
  · intro h x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact h k

theorem exchange_criteria_missing (f : Criterion → FactStatus) :
    ruleContent.expected f = .negated ↔ ∃ k, f k = .negated := by
  have missing (x y : FactStatus) :
      x.and y = .negated ↔ x = .negated ∨ y = .negated := by
    cases x <;> cases y <;> decide
  change ((f .operatingYears).and ((f .finances).and ((f .minimumPublicRatio).and
    ((f .governance).and ((f .integrity).and .established))))) = _ ↔ _
  simp only [missing]
  constructor
  · rintro (h|h|h|h|h|h)
    · exact ⟨.operatingYears,h⟩
    · exact ⟨.finances,h⟩
    · exact ⟨.minimumPublicRatio,h⟩
    · exact ⟨.governance,h⟩
    · exact ⟨.integrity,h⟩
    · contradiction
  · rintro ⟨k,h⟩
    cases k <;> simp [h]

example (s : FactStatus) :
    ruleContent.expected (fun k => if k = .integrity then s else .established) = s := by
  cases s <;> rfl

/-- 第一项为依业务规则终止的义务，第二项为义务已触发但未按规则终止。 -/
@[legal_model] def delist :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 48 "1"
       "上市交易的证券，有证券交易所规定的终止上市情形的，由证券交易所按照业务规则终止其上市交易。"
     methods := [.literal]
     conclusion := "证券已上市交易且出现交易所规定的终止情形时，交易所须按业务规则终止。"
     scopeNote := "不自行补列终止事由，按作出处理前的上市状态判断。"
     externalFacts := ["已上市交易、规定情形存在、交易所已按业务规则终止。"] },
   fun listed ground performed =>
     let duty := listed.and ground
     (duty, duty.and performed.not)⟩

theorem exchange_delist_basis (l g p : FactStatus) :
    delist.expected l g p =
      (if l = .negated ∨ g = .negated then (.negated, .negated)
       else if l = .established ∧ g = .established then (.established, p.not)
       else (.undetermined, if p = .established then .negated else .undetermined)) := by
  cases l <;> cases g <;> cases p <;> rfl

/-- 交易所作出终止决定后，分别核查及时公告及报国务院证券监督管理机构备案。 -/
@[legal_model] def delistNotices :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 48 "2"
       "证券交易所决定终止证券上市交易的，应当及时公告，并报国务院证券监督管理机构备案。"
     methods := [.literal]
     conclusion := "决定触发两项义务，第二、三项分别表示未及时公告和未备案。"
     scopeNote := "不为备案另设日数，不以终止事由已核实替代实际决定。"
     externalFacts := ["交易所已作出终止决定、已及时公告、已向法定机关备案。"] },
   fun decision timely filed => (decision, decision.and timely.not, decision.and filed.not)⟩

theorem exchange_delist_notices (d a f : FactStatus) :
    delistNotices.expected d a f =
      (if d = .established then (.established, a.not, f.not)
       else if d = .negated then (.negated, .negated, .negated)
       else (.undetermined, if a = .established then .negated else .undetermined,
         if f = .established then .negated else .undetermined)) := by
  cases d <;> cases a <;> cases f <;> rfl

theorem exchange_decision_without_confirmed_ground (a f : FactStatus) :
    (delist.expected .established .undetermined .undetermined).1 = .undetermined ∧
    delistNotices.expected .established a f = (.established, a.not, f.not) := by
  exact ⟨rfl, exchange_delist_notices .established a f⟩

/-- 复核对象为交易所作出的决定。 -/
@[legal_model, legal_non_action] inductive DecisionKind where
  | refusal | termination
  deriving DecidableEq

@[legal_model] def reviewable : LegalModel (List DecisionKind) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 49 "1"
       "不予上市交易、终止上市交易决定"
     methods := [.literal]
     conclusion := "不予上市与终止上市均列入复核对象。"
     scopeNote := "仅列本条两类决定。" },
   [.refusal, .termination]⟩

@[legal_model] def decisionTerms : LegalModel.EnumerationMapping reviewable where
  entries := [("不予上市交易", [.refusal]), ("终止上市交易", [.termination])]

/-- 按决定种类核实交易所是否作出该决定且当事人不服。另查拟申请的去向。 -/
@[legal_model] def reviewRoute :
    LegalModel ((DecisionKind → FactStatus) → (DecisionKind → FactStatus) → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 49 "1"
       "对证券交易所作出的不予上市交易、终止上市交易决定不服的，可以向证券交易所设立的复核机构申请复核。"
     methods := [.literal]
     conclusion := "不服任一明列决定即可申请，拟向该交易所设立的复核机构申请才符合本条去向。"
     scopeNote := "逐类检查各自受争议的决定，不把申请权当作已受理或决定停止执行。"
     externalFacts := ["每类决定是否由该交易所作出、对相应决定是否不服、拟申请机构是否由该交易所设立。"] },
   fun issued opposed forum =>
     let disputed := fun k => (issued k).and (opposed k)
     let right := reviewable.expected.foldr (fun k rest => (disputed k).or rest) .negated
     (right, right.and forum)⟩

theorem exchange_review_routes (i o : DecisionKind → FactStatus) (v : FactStatus) :
    let f := fun k => (i k).and (o k)
    reviewRoute.expected i o v =
      (if f .refusal = .established ∨ f .termination = .established then (.established, v)
       else if f .refusal = .negated ∧ f .termination = .negated then (.negated, .negated)
       else (.undetermined, if v = .negated then .negated else .undetermined)) := by
  intro f
  change (FactStatus.or (f .refusal) ((f .termination).or .negated),
    ((f .refusal).or ((f .termination).or .negated)).and v) = _
  cases f .refusal <;> cases f .termination <;> cases v <;> rfl

-- 交易所只作出不予上市决定，另一类决定的异议不能移用。
example (v : FactStatus) :
    reviewRoute.expected (fun k => if k = .refusal then .established else .negated)
      (fun k => if k = .termination then .established else .negated) v =
      (.negated, .negated) := rfl

/-- 第61条的机构类别。从业人员依其所属机构逐类核实。 -/
@[legal_model, legal_non_action] inductive Institution where
  | venue | broker | clearing | service
  deriving DecidableEq

@[legal_model] def institutions : LegalModel (List Institution) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 61 "1"
       "证券交易场所、证券公司、证券登记结算机构、证券服务机构"
     methods := [.literal]
     conclusion := "分别核实四类机构。"
     scopeNote := "从业人员另按对应的机构类别核实。" },
   [.venue, .broker, .clearing, .service]⟩

@[legal_model] def institutionTerms : LegalModel.EnumerationMapping institutions where
  entries := [("证券交易场所", [.venue]), ("证券公司", [.broker]),
    ("证券登记结算机构", [.clearing]), ("证券服务机构", [.service])]

@[legal_model] def reporter :
    LegalModel ((Institution → FactStatus) → (Institution → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 61 "1"
       "证券交易场所、证券公司、证券登记结算机构、证券服务机构及其从业人员对证券交易中发现的禁止的交易行为，应当及时向证券监督管理机构报告。"
     methods := [.literal]
     conclusion := "任一类机构或该类机构从业人员均属报告主体。"
     scopeNote := "只判主体范围，同一对象兼为机构本身和自然人从业者的记录矛盾，退回核实。"
     externalFacts := ["逐类核实行为人自身为机构、行为人为其从业人员两种身份。"] },
   fun org staff =>
     let anyRole := fun f : Institution → FactStatus =>
       institutions.expected.foldr (fun k rest => (f k).or rest) .negated
     let x := anyRole org
     let y := anyRole staff
     if x = .established ∧ y = .established then .undetermined else x.or y⟩

-- 同一主体同时被确认为机构本身和自然人从业者时，先核对主体身份。
open Classical in
theorem securities_reporter_status (o s : Institution → FactStatus) :
    reporter.expected o s =
      (if (∃ k, o k = .established) ∧ (∃ k, s k = .established) then .undetermined
       else if (∃ k, o k = .established) ∨ (∃ k, s k = .established) then .established
       else if (∀ k, o k = .negated) ∧ (∀ k, s k = .negated) then .negated
       else .undetermined) := by
  let anyRole := fun f : Institution → FactStatus =>
    institutions.expected.foldr (fun k rest => (f k).or rest) .negated
  have yes (x y : FactStatus) :
      x.or y = .established ↔ x = .established ∨ y = .established := by
    cases x <;> cases y <;> decide
  have hit (f : Institution → FactStatus) : anyRole f = .established ↔ ∃ k, f k = .established := by
    change ((f .venue).or ((f .broker).or ((f .clearing).or ((f .service).or .negated)))) = _ ↔ _
    simp only [yes]
    constructor
    · rintro (h|h|h|h|h)
      · exact ⟨.venue,h⟩
      · exact ⟨.broker,h⟩
      · exact ⟨.clearing,h⟩
      · exact ⟨.service,h⟩
      · contradiction
    · rintro ⟨k,h⟩
      cases k <;> simp [h]
  have miss (f : Institution → FactStatus) : anyRole f = .negated ↔ ∀ k, f k = .negated := by
    change ((f .venue).or ((f .broker).or ((f .clearing).or ((f .service).or .negated)))) = _ ↔ _
    simp only [FactStatus.or_eq_negated_iff]
    constructor
    · rintro ⟨a,b,c,d,_⟩ k
      cases k <;> assumption
    · exact fun h => ⟨h _, h _, h _, h _, trivial⟩
  change (if anyRole o = .established ∧ anyRole s = .established then FactStatus.undetermined
    else (anyRole o).or (anyRole s)) = _
  simp only [← hit, ← miss]
  cases anyRole o <;> cases anyRole s <;> rfl

/-- 依次返回发现禁止交易这一客观条件、主体的报告义务、未及时向监管机构报告。 -/
@[legal_model] def discoveryReport :
    LegalModel ((Institution → FactStatus) → (Institution → FactStatus) →
      FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := reporter.reading.source
     methods := [.literal]
     conclusion := "证券交易中发现禁止交易行为，明列主体应及时向证券监督管理机构报告。"
     scopeNote := "未确认属于列举主体时，仅计算客观条件，该主体义务与履行缺漏待核。"
     externalFacts := ["机构与从业身份、证券交易中发现行为、该行为属禁止交易、已及时报告法定机关。"] },
   fun org staff found prohibited timely =>
     let condition := found.and prohibited
     if reporter.expected org staff = .established then
       (condition, condition, condition.and timely.not)
     else (condition, .undetermined, .undetermined)⟩

theorem securities_discovery_in_scope (o s : Institution → FactStatus)
    (f p t : FactStatus) (h : reporter.expected o s = .established) :
    discoveryReport.expected o s f p t =
      (if f = .negated ∨ p = .negated then (.negated, .negated, .negated)
       else if f = .established ∧ p = .established then (.established, .established, t.not)
       else (.undetermined, .undetermined, if t = .established then .negated else .undetermined)) := by
  change (if reporter.expected o s = .established then _ else _) = _
  rw [ite_eq_left h]
  cases f <;> cases p <;> cases t <;> rfl

theorem securities_reporter_unconfirmed (o s : Institution → FactStatus)
    (f p t : FactStatus) (h : reporter.expected o s ≠ .established) :
    discoveryReport.expected o s f p t = (f.and p, .undetermined, .undetermined) :=
  ite_eq_right h

-- 交易者已经向交易所报告，服务机构从业人员仍可能遗漏向监管机构报告。
example :
    (programChecks.expected .established .negated .established .established
      .established .negated).2.1 = .negated ∧
    discoveryReport.expected (fun _ => .negated)
      (fun k => if k = .service then .established else .undetermined)
      .established .established .negated = (.established, .established, .established) := by
  exact ⟨rfl, rfl⟩

example (t : FactStatus) :
    discoveryReport.expected (fun _ => .established) (fun _ => .established)
      .established .established t = (.established, .undetermined, .undetermined) := rfl

-- 同时固定主引和辅引位置。
example :
    let loc := fun s : LawSource.SourceText => (s.provision.article, s.provision.paragraph)
    [programChecks.reading, listingFile.reading, bondArrangement.reading, criteria.reading,
     ruleContent.reading, delist.reading, delistNotices.reading, reviewable.reading,
     reviewRoute.reading, institutions.reading, reporter.reading, discoveryReport.reading].map
      (fun r => (loc r.source, r.supporting.map (fun s => loc s.source))) =
      [((45,"1"),[]), ((46,"1"),[(47,"1")]), ((46,"2"),[]), ((47,"2"),[]),
       ((47,"2"),[]), ((48,"1"),[]), ((48,"2"),[]), ((49,"1"),[]),
       ((49,"1"),[]), ((61,"1"),[]), ((61,"1"),[]), ((61,"1"),[])] := rfl

end CnLaw.Semantics.CivilCommercial.Securities.ListingReview
