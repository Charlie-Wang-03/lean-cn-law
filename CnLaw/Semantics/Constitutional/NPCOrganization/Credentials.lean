import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.LegalModel.Builders

/-!
# 《中华人民共和国全国人民代表大会组织法》第9、42条
2021年3月11日修正，3月12日起施行。
https://www.12371.cn/2021/03/12/ARTI1615516027738812.shtml
以同一人、同次选举为核对单位。时点为同一时间轴上的事件序号，同日可有先后。
-/

namespace CnLaw.Semantics.Constitutional.NPCOrganization.Credentials

open CnLaw CnLaw.Organization

/-- 卷宗中的核查栏。SC 为全国人大常委会。
报告栏要求该次常委会决定确以本次审查委员会报告为据。 -/
@[legal_model, legal_non_action] inductive Field where
  | currentOpening | nextOpening | fifthAnniversary
  | reviewedByCommittee | afterElection | basedOnReport | confirmedBySC
  | individuallyInvalidBySC | publishedBySC | beforeOpening
  deriving DecidableEq, Repr

@[legal_source] def reviewSource : LawSource.SourceText where
  provision := ⟨.registered "cn_02_006", "2021-03-11", .ordinary 9, "1"⟩
  quotation := "全国人民代表大会代表选出后，由全国人民代表大会常务委员会代表资格审查委员会进行审查。"

@[legal_model] def reviewFields : LegalModel (List Field) :=
  reviewSource.literalModel
    "选出后由代表资格审查委员会审查。" "只核审查主体与时序。"
    [.reviewedByCommittee, .afterElection]

@[legal_model] def reviewTerms : LegalModel.EnumerationMapping reviewFields :=
  reviewFields.mapSingleExplicit "全国人民代表大会代表选出后，由全国人民代表大会常务委员会代表资格审查委员会进行审查。"
    [.reviewedByCommittee, .afterElection]

@[norm_projection] def reviewProjection : LegalModel.EnumerationProjection reviewFields :=
  reviewTerms.statement .procedure "全国人民代表大会常务委员会代表资格审查委员会"
    (decode := reviewTerms.decodeExact
      "对全国人民代表大会代表资格进行审查"
      "全国人民代表大会代表选出后，由全国人民代表大会常务委员会代表资格审查委员会进行审查。")
    (prerequisites := ["代表选出后"])
    (proceduralTiming := some "代表选出后")
    (variants := [(fun _ => "无需审查", none), (fun _ => "", none)])
    (wrongActors := ["全国人民代表大会常务委员会"])

@[legal_source] def decisionSource : LawSource.SourceText where
  provision := ⟨.registered "cn_02_006", "2021-03-11", .ordinary 9, "2"⟩
  quotation := "全国人民代表大会常务委员会根据代表资格审查委员会提出的报告，确认代表的资格或者确定个别代表的当选无效，在每届全国人民代表大会第一次会议前公布代表名单。"

@[legal_model] def decisionFields : LegalModel (List Field) :=
  decisionSource.literalModel
    "常委会依报告对个人作二择决定，首次会议前公布名单。" "决定与公布分开核对，公布不决定资格。"
    [.basedOnReport, .confirmedBySC, .individuallyInvalidBySC, .publishedBySC, .beforeOpening]

@[legal_model] def decisionTerms : LegalModel.EnumerationMapping decisionFields :=
  decisionFields.mapSingleExplicit "全国人民代表大会常务委员会根据代表资格审查委员会提出的报告，确认代表的资格或者确定个别代表的当选无效，在每届全国人民代表大会第一次会议前公布代表名单。"
    [.basedOnReport, .confirmedBySC, .individuallyInvalidBySC, .publishedBySC, .beforeOpening]

@[norm_projection] def decisionProjection : LegalModel.EnumerationProjection decisionFields :=
  decisionTerms.statement .procedure "全国人民代表大会常务委员会"
    (decode := decisionTerms.decodeExact
      "根据代表资格审查委员会提出的报告，确认代表的资格或者确定个别代表的当选无效，在每届全国人民代表大会第一次会议前公布代表名单"
      "全国人民代表大会常务委员会根据代表资格审查委员会提出的报告，确认代表的资格或者确定个别代表的当选无效，在每届全国人民代表大会第一次会议前公布代表名单。")
    (proceduralTiming := some "每届全国人民代表大会第一次会议前")
    (variants := [(fun _ => "无需审查", none), (fun _ => "", none)])
    (wrongActors := ["代表资格审查委员会"])

@[legal_source] def replacementSource : LawSource.SourceText where
  provision := ⟨.registered "cn_02_006", "2021-03-11", .ordinary 9, "3"⟩
  quotation := "对补选的全国人民代表大会代表，依照前款规定进行代表资格审查。"

@[legal_model] def replacementFields : LegalModel (List Field) :=
  replacementSource.literalModel
    "补选也须代表资格审查并适用前款的报告和决定规则。" "不由转引推算补选公布期限。"
    [.reviewedByCommittee, .basedOnReport, .confirmedBySC, .individuallyInvalidBySC]

@[legal_model] def replacementTerms : LegalModel.EnumerationMapping replacementFields :=
  replacementFields.mapSingleExplicit "对补选的全国人民代表大会代表，依照前款规定进行代表资格审查。"
    [.reviewedByCommittee, .basedOnReport, .confirmedBySC, .individuallyInvalidBySC]

@[norm_projection] def replacementProjection : LegalModel.EnumerationProjection replacementFields :=
  replacementTerms.statement .procedure "全国人民代表大会常务委员会代表资格审查委员会"
    (decode := replacementTerms.decodeExact
      "对补选的全国人民代表大会代表进行代表资格审查"
      "对补选的全国人民代表大会代表，依照前款规定进行代表资格审查。")
    (prerequisites := ["对补选的全国人民代表大会代表"])
    (variants := [(fun _ => "无需审查", none), (fun _ => "", none)])
    (wrongActors := ["委员长会议"])

@[legal_source] def termSource : LawSource.SourceText where
  provision := ⟨.registered "cn_02_006", "2021-03-11", .ordinary 42, "1"⟩
  quotation := "全国人民代表大会代表每届任期五年，从每届全国人民代表大会举行第一次会议开始，到下届全国人民代表大会举行第一次会议为止。"

/-- i_68 只收录到“为止”。投影用真实节录，届期判断仍绑定整款。 -/
@[legal_model] def termFields : LegalModel (List Field) :=
  (termSource.atPosition (.ordinary 42) "1"
    "全国人民代表大会代表每届任期五年，从每届全国人民代表大会举行第一次会议开始，到下届全国人民代表大会举行第一次会议为止").literalModel
    "本届首次会议起算，核对下届首次会议与五周年。"
    "保留两个止点，不据此决定个人资格。"
    [.currentOpening, .nextOpening, .fifthAnniversary]

@[legal_model] def termTerms : LegalModel.EnumerationMapping termFields :=
  termFields.mapSingleExplicit "全国人民代表大会代表每届任期五年，从每届全国人民代表大会举行第一次会议开始，到下届全国人民代表大会举行第一次会议为止"
    [.currentOpening, .nextOpening, .fifthAnniversary]

@[norm_projection] def termProjection : LegalModel.EnumerationProjection termFields :=
  termTerms.statement .composition "全国人民代表大会代表"
    (decode := termTerms.decodeExact
      "每届任期五年，从每届全国人民代表大会举行第一次会议开始，到下届全国人民代表大会举行第一次会议为止"
      "全国人民代表大会代表每届任期五年，从每届全国人民代表大会举行第一次会议开始，到下届全国人民代表大会举行第一次会议为止")
    (proceduralTiming := some "每届任期五年")
    (quantityConstraint := some "五年")
    (variants := [(fun _ => "每届任期四年", none), (fun _ => "", none)])
    (wrongActors := ["全国人民代表大会常务委员会组成人员"])

/-- 结论是卷宗所能支持的常委会决定。程序不符、记录互斥或已核实均无决定
归入 mismatch，不能据此宣告当选无效。 -/
@[legal_model, legal_non_action] inductive Finding where
  | confirmation | individualInvalidity | mismatch | pending
  deriving DecidableEq, Repr

attribute [legal_auxiliary "卷宗程序不符、决定记录冲突或均明确不存在，并非法定决定"] Finding.mismatch
attribute [legal_auxiliary "证据尚不足以核定程序或决定的核查状态"] Finding.pending

@[legal_model] def decisions : LegalModel (List Finding) :=
  decisionSource.literalModel "常委会对同一人的两类决定。" "仅列明文决定，核查状态另计。"
    [.confirmation, .individualInvalidity]

@[legal_model] def decisionNames : LegalModel.EnumerationMapping decisions where
  entries := [("确认代表的资格", [.confirmation]), ("确定个别代表的当选无效", [.individualInvalidity])]

/-- 同一时间基准。缺少时点与时序相反严格区分。 -/
@[legal_model] def earlier : Option Nat → Option Nat → FactStatus
  | some a, some b => FactStatus.ofBool (decide (a < b))
  | _, _ => .undetermined

@[legal_model] def reviewModel :
    LegalModel (Option Nat → Option Nat → FactStatus → FactStatus) :=
  LegalModel.literal reviewFields.reading.source
    "代表选出后由代表资格审查委员会审查。" "不以审查代替常委会的资格决定。"
    (fun elected reviewed committee => committee.and (earlier elected reviewed))
    (externalFacts := ["选出、审查时点及实际审查主体。"])

@[legal_model] def resolve (procedure yes no : FactStatus) : Finding :=
  match yes, no with
  | .established, .established | .negated, .negated => .mismatch
  | _, _ =>
    match procedure with
    | .negated => .mismatch
    | .undetermined => .pending
    | .established =>
      match yes, no with
      | .established, .negated => .confirmation
      | .negated, .established => .individualInvalidity
      | _, _ => .pending

/-- 对两类卷宗分别取证。补选只转引同一报告与决定程序，不复用换届卷宗。 -/
@[legal_model, legal_non_action] inductive Route where
  | general | byElection
  deriving DecidableEq, Repr

@[legal_model] def routes : LegalModel (List Route) :=
  decisionSource.literalModel "区分换届名单和补选审查的卷宗。"
    "换届以每届首次会议为参照，补选按第3款识别。" [.general, .byElection]
    (supporting := [⟨replacementSource, .relatedProvision, "补选代表适用前款审查规则。"⟩])

@[legal_model] def routeNames : LegalModel.EnumerationMapping routes where
  entries := [("在每届全国人民代表大会第一次会议前公布代表名单", [.general]),
              ("对补选的全国人民代表大会代表", [.byElection])]

@[legal_model] def decisionModel :
    LegalModel (Route → Option Nat → Option Nat → (Route → Field → FactStatus) → Finding) :=
  LegalModel.literal decisionFields.reading.source
    "选出后经审查，常委会依报告确认资格或确定该人当选无效，补选同核。"
    "逐人核对同一决定，缺证不作否定，名单另核。"
    (fun route elected reviewed files =>
      let f := files route
      resolve ((reviewModel.expected elected reviewed (f .reviewedByCommittee)).and
        (f .basedOnReport)) (f .confirmedBySC) (f .individuallyInvalidBySC))
    (supporting := [⟨reviewSource, .relatedProvision, "第1款的审查。"⟩,
      ⟨replacementFields.reading.source, .relatedProvision, "第3款转引前款。"⟩])
    (externalFacts := ["同次选举与审查时点、审查主体、报告依据、常委会两类决定各自的核证状态。"])

theorem review_after_iff (a b : Nat) (committee : FactStatus) :
    reviewModel.expected (some a) (some b) committee = .established ↔
      committee = .established ∧ a < b := by
  change committee.and (FactStatus.ofBool (decide (a < b))) = .established ↔ _
  rw [FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff, decide_eq_true_iff]

theorem resolve_iff (p yes no : FactStatus) :
    (resolve p yes no = .confirmation ↔
      p = .established ∧ yes = .established ∧ no = .negated) ∧
    (resolve p yes no = .individualInvalidity ↔
      p = .established ∧ yes = .negated ∧ no = .established) := by
  cases p <;> cases yes <;> cases no <;> decide

/-- 程序明确不符、相互冲突或明确缺少两种决定才是 mismatch。
其余未能形成唯一且有程序支持的决定时保留待核。 -/
example (p yes no : FactStatus) :
    (resolve p yes no = .mismatch ↔
      p = .negated ∨ (yes = no ∧ yes ≠ .undetermined)) ∧
    (resolve p yes no = .pending ↔
      p ≠ .negated ∧ (yes ≠ no ∨ yes = .undetermined) ∧
      (p = .undetermined ∨ yes = .undetermined ∨ no = .undetermined)) := by
  cases p <;> cases yes <;> cases no <;> decide

/-- 对任一路径和任意时间输入，四种核查结果由本次卷宗的独立事实完整确定。 -/
theorem decision_complete (r : Route) (a b : Option Nat)
    (files : Route → Field → FactStatus) :
    let p := (files r .reviewedByCommittee).and (earlier a b) |>.and (files r .basedOnReport)
    let y := files r .confirmedBySC
    let n := files r .individuallyInvalidBySC
    decisionModel.expected r a b files =
      if p = .negated ∨ (y = n ∧ y ≠ .undetermined) then .mismatch
      else if p = .established ∧ y = .established ∧ n = .negated then .confirmation
      else if p = .established ∧ y = .negated ∧ n = .established then .individualInvalidity
      else .pending := by
  simp only
  change resolve (((files r .reviewedByCommittee).and (earlier a b)).and
    (files r .basedOnReport)) (files r .confirmedBySC) (files r .individuallyInvalidBySC) = _
  generalize ((files r .reviewedByCommittee).and (earlier a b)).and (files r .basedOnReport) = p
  generalize files r .confirmedBySC = y
  generalize files r .individuallyInvalidBySC = n
  cases p <;> cases y <;> cases n <;> decide

/-- 缺少报告依据的证据时，即使已知审查合规且有唯一的确认记录，也不能确认程序完备。 -/
theorem missing_report_pending (r : Route) (a b : Nat) (files : Route → Field → FactStatus)
    (order : a < b) (review : files r .reviewedByCommittee = .established)
    (report : files r .basedOnReport = .undetermined)
    (yes : files r .confirmedBySC = .established)
    (no : files r .individuallyInvalidBySC = .negated) :
    decisionModel.expected r (some a) (some b) files = .pending := by
  change resolve ((reviewModel.expected (some a) (some b) (files r .reviewedByCommittee)).and
    (files r .basedOnReport)) (files r .confirmedBySC) (files r .individuallyInvalidBySC) = _
  rw [(review_after_iff _ _ _).mpr ⟨review, order⟩, report, yes, no]
  rfl

theorem individual_invalidity_iff (r : Route) (a b : Nat) (files : Route → Field → FactStatus) :
    decisionModel.expected r (some a) (some b) files = .individualInvalidity ↔
      files r .reviewedByCommittee = .established ∧ a < b ∧
      files r .basedOnReport = .established ∧ files r .confirmedBySC = .negated ∧
      files r .individuallyInvalidBySC = .established := by
  change resolve ((reviewModel.expected (some a) (some b) (files r .reviewedByCommittee)).and
    (files r .basedOnReport)) (files r .confirmedBySC) (files r .individuallyInvalidBySC)
      = .individualInvalidity ↔ _
  rw [(resolve_iff _ _ _).2, FactStatus.and_eq_established_iff, review_after_iff]
  simp only [and_assoc]

theorem by_election_confirmation_iff (a b : Nat) (files : Route → Field → FactStatus) :
    decisionModel.expected .byElection (some a) (some b) files = .confirmation ↔
      files .byElection .reviewedByCommittee = .established ∧ a < b ∧
      files .byElection .basedOnReport = .established ∧
      files .byElection .confirmedBySC = .established ∧
      files .byElection .individuallyInvalidBySC = .negated := by
  change resolve ((reviewModel.expected (some a) (some b)
    (files .byElection .reviewedByCommittee)).and (files .byElection .basedOnReport))
      (files .byElection .confirmedBySC) (files .byElection .individuallyInvalidBySC)
        = .confirmation ↔ _
  rw [(resolve_iff _ _ _).1, FactStatus.and_eq_established_iff, review_after_iff]
  simp only [and_assoc]

example :
    reviewModel.expected (some 7) (some 7) .established = .negated ∧
    reviewModel.expected none (some 7) .established = .undetermined ∧
    reviewModel.expected (some 7) none .negated = .negated ∧
    reviewModel.expected (some 7) (some 8) .undetermined = .undetermined := by decide

example :
    decisionModel.expected .byElection (some 2) (some 3)
      (fun _ f => if f = .individuallyInvalidBySC then .negated else .established) = .confirmation ∧
    decisionModel.expected .general (some 2) (some 3)
      (fun _ f => if f = .confirmedBySC then .negated else .established) = .individualInvalidity ∧
    decisionModel.expected .byElection (some 2) (some 3)
      (fun _ f => match f with
        | .basedOnReport => .undetermined
        | .confirmedBySC => .negated
        | _ => .established) = .pending ∧
    decisionModel.expected .general (some 2) (some 3)
      (fun _ _ => .established) = .mismatch := by decide

open CnLaw.TimePeriod CnLaw.Interpretation

/-- 日内位置用同一标尺的序号表示。日期相同时才需要日内证据。 -/
@[legal_model] structure Moment where
  date : Ymd
  tick : Option Nat
  deriving DecidableEq, Repr

@[legal_model] def before (a b : Moment) : FactStatus :=
  if !a.date.valid || !b.date.valid then .undetermined
  else if a.date == b.date then earlier a.tick b.tick
  else FactStatus.ofBool (a.date.lt b.date)

/-- 换届公布记录与任期共用首次会议时点。 -/
@[legal_model] def datedNotice : LegalModel (Option Route → FactStatus → Moment → Moment → FactStatus) :=
  decisionSource.literalModel "换届名单须由常委会在本届首次会议前公布。"
    "同日按时点先后，时点不清不按日界推断。"
    (fun route publisher notice opening =>
      match route with
      | some .general => publisher.and (before notice opening)
      | _ => .undetermined)
    (supporting := [⟨replacementSource, .relatedProvision, "第3款转引审查，补选公布期限留待核实。"⟩])

theorem publication_iff (n o : Moment) (publisher : FactStatus) :
    datedNotice.expected (some .general) publisher n o = .established ↔
      publisher = .established ∧ before n o = .established := by
  exact FactStatus.and_eq_established_iff _ _

theorem same_day_publication_iff (d : Ymd) (hd : d.valid = true)
    (a b : Nat) (publisher : FactStatus) :
    datedNotice.expected (some .general) publisher ⟨d, some a⟩ ⟨d, some b⟩ = .established ↔
      publisher = .established ∧ a < b := by
  rw [publication_iff]
  simp [before, hd, earlier, FactStatus.ofBool_eq_established_iff]

theorem by_election_deadline_open (publisher : FactStatus) (n o : Moment) :
    datedNotice.expected (some .byElection) publisher n o = .undetermined := by
  rfl

@[legal_model] structure TermQuery where
  opening : Moment
  successor : Option Moment
  query : Moment
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Endpoint where
  | meeting | anniversary
  deriving DecidableEq, Repr

@[legal_model] def endpoints : LegalModel (List Endpoint) :=
  termSource.literalModel "分别核对下届首会与五年期限。" "两个比较基准，未推定有选择权。"
    [.meeting, .anniversary]

@[legal_model] def endpointNames : LegalModel.EnumerationMapping endpoints where
  entries := [("到下届全国人民代表大会举行第一次会议为止", [.meeting]),
              ("每届任期五年", [.anniversary])]

/-- 五年按公历对应日计算，默认取与开会相同的日内位置，属候选假设。 -/
@[legal_model] def untilEnd (e : Endpoint) (q : TermQuery) : FactStatus :=
  match e with
  | .meeting =>
    match q.successor with
    | none => .undetermined
    | some s =>
      if before q.opening s = .established then before q.query s else .undetermined
  | .anniversary =>
    match computePeriodEnd q.opening.date (.years 5) .excludeStartDay .noRollover
        (fun _ => .unknown) with
    | .unknown _ => .undetermined
    | .determined d => before q.query ⟨d, q.opening.tick⟩

@[legal_model] def inTerm : LegalModel (Endpoint → TermQuery → FactStatus) :=
  termSource.literalModel "本届首次会议起算，分别检验下届首次会议及公历五年两种止点。"
    "闭开区间，仅核届期。下届时点缺失或不晚于本届时，会议止点待核。"
    (fun e q => (before q.query q.opening).not.and (untilEnd e q))
    (assumptions := ["周年用公历对应日，无对应日取当月末日，同一日内位置，不作节假日顺延。"])
    (externalFacts := ["两届首次会议和查询时点，日内先后不明时保留缺证。"])

/-- 任期判断和节录投影引用同一法定条款：2021 年修正版第 42 条第 1 款。
条款定位依据官方公布的全文；节录去掉句末标点，不改变其条款位置。 -/
theorem term_source_binding :
    termSource.provision = ⟨.registered "cn_02_006", "2021-03-11", .ordinary 42, "1"⟩ ∧
    inTerm.reading.source = termSource ∧
    termFields.reading.source.provision = termSource.provision := by
  exact ⟨rfl, rfl, rfl⟩

/-- 会前公布不能提前开启新届任期，两个止点均如此，且不要求下届日期已知。 -/
theorem timely_notice_precedes_term (publisher : FactStatus) (n o : Moment)
    (s : Option Moment) (e : Endpoint)
    (h : datedNotice.expected (some .general) publisher n o = .established) :
    inTerm.expected e ⟨o, s, n⟩ = .negated := by
  have ht := ((publication_iff n o publisher).mp h).2
  change (before n o).not.and (untilEnd e ⟨o, s, n⟩) = .negated
  rw [ht]
  rfl

-- 不同有效日期已有先后，毋须补齐日内证据。直接由日期假设检验两个公开输出。
example (a b : Ymd) (ha : a.valid = true) (hb : b.valid = true)
    (hne : (a == b) = false) (hlt : a.lt b = true)
    (i j : Option Nat) (s : Option Moment) (e : Endpoint) :
    datedNotice.expected (some .general) .established ⟨a, i⟩ ⟨b, j⟩ = .established ∧
    inTerm.expected e ⟨⟨b, j⟩, s, ⟨a, i⟩⟩ = .negated := by
  have h := (publication_iff ⟨a, i⟩ ⟨b, j⟩ .established).mpr
    ⟨rfl, by simp [before, ha, hb, hne, hlt, FactStatus.ofBool]⟩
  exact ⟨h, timely_notice_precedes_term _ _ _ s e h⟩

theorem in_term_iff (q : TermQuery) (e : Endpoint) :
    inTerm.expected e q = .established ↔
      before q.query q.opening = .negated ∧ untilEnd e q = .established := by
  change (before q.query q.opening).not.and (untilEnd e q) = .established ↔ _
  rw [FactStatus.and_eq_established_iff]
  cases before q.query q.opening <;> simp [FactStatus.not]

theorem anniversary_end_iff (q : TermQuery) (d : Ymd)
    (h : computePeriodEnd q.opening.date (.years 5) .excludeStartDay .noRollover
      (fun _ => .unknown) = .determined d) :
    inTerm.expected .anniversary q = .established ↔
      before q.query q.opening = .negated ∧
      before q.query ⟨d, q.opening.tick⟩ = .established := by
  rw [in_term_iff]
  simp [untilEnd, h]

/-- 五周年无法算出时，仍保留起点检查及三态合取。 -/
theorem anniversary_unknown_complete (q : TermQuery) (reason : TimeUnknownReason)
    (h : computePeriodEnd q.opening.date (.years 5) .excludeStartDay .noRollover
      (fun _ => .unknown) = .unknown reason) :
    inTerm.expected .anniversary q = (before q.query q.opening).not.and .undetermined := by
  change (before q.query q.opening).not.and (untilEnd .anniversary q) = _
  simp [untilEnd, h]

theorem meeting_end_iff (o s t : Moment) :
    inTerm.expected .meeting ⟨o, some s, t⟩ = .established ↔
      before t o = .negated ∧ before o s = .established ∧ before t s = .established := by
  rw [in_term_iff]
  simp [untilEnd]
  split <;> simp_all

/-- 下届首会缺失，起点前为否，其他情况按三态合取保留缺证。 -/
theorem meeting_missing_complete (o t : Moment) :
    inTerm.expected .meeting ⟨o, none, t⟩ = (before t o).not.and .undetermined := by
  rfl

/-- 下届首会未确认晚于本届时，同样保留缺证，包括倒序与日内顺序未知。 -/
theorem meeting_unverified_complete (o s t : Moment)
    (h : before o s ≠ .established) :
    inTerm.expected .meeting ⟨o, some s, t⟩ = (before t o).not.and .undetermined := by
  change (before t o).not.and (if before o s = .established then before t s else .undetermined) = _
  simp only [h, ↓reduceIte]

/-- 提前换届时，在下届开会这一刻，会议读法已止，周年读法尚未届满。 -/
theorem early_transition_diverges :
    DisagreeOn
      (fun q : TermQuery => q.opening.date.valid = true ∧
        q.successor = some q.query ∧ before q.opening q.query = .established)
      (fun q => inTerm.expected .meeting q = .established)
      (fun q => inTerm.expected .anniversary q = .established) := by
  refine ⟨⟨⟨⟨2024, 2, 29⟩, some 2⟩, some ⟨⟨2029, 2, 27⟩, some 1⟩,
    ⟨⟨2029, 2, 27⟩, some 1⟩⟩, ?_, ?_⟩
  · decide
  · right
    constructor <;> decide

example :
    let o : Moment := ⟨⟨2024, 2, 29⟩, some 2⟩
    let s : Moment := ⟨⟨2029, 3, 1⟩, some 2⟩
    let t : Moment := ⟨⟨2029, 2, 28⟩, some 2⟩
    datedNotice.expected (some .general) .established ⟨o.date, some 1⟩ o = .established ∧
    datedNotice.expected (some .general) .established o o = .negated ∧
    datedNotice.expected none .established ⟨o.date, some 1⟩ o = .undetermined ∧
    datedNotice.expected (some .general) .undetermined ⟨o.date, some 1⟩ o = .undetermined ∧
    datedNotice.expected (some .general) .negated ⟨o.date, none⟩ o = .negated ∧
    datedNotice.expected (some .general) .established ⟨⟨2024, 2, 30⟩, some 1⟩ o = .undetermined ∧
    inTerm.expected .meeting ⟨o, none, ⟨o.date, some 1⟩⟩ = .negated ∧
    inTerm.expected .meeting ⟨o, some s, ⟨o.date, none⟩⟩ = .undetermined ∧
    datedNotice.expected (some .general) .established ⟨o.date, none⟩ o = .undetermined ∧
    inTerm.expected .meeting ⟨o, some s, o⟩ = .established ∧
    inTerm.expected .meeting ⟨o, none, o⟩ = .undetermined ∧
    inTerm.expected .meeting ⟨o, some o, o⟩ = .undetermined ∧
    inTerm.expected .meeting ⟨o, some s, t⟩ = .established ∧
    inTerm.expected .anniversary ⟨o, some s, t⟩ = .negated := by decide

end CnLaw.Semantics.Constitutional.NPCOrganization.Credentials
