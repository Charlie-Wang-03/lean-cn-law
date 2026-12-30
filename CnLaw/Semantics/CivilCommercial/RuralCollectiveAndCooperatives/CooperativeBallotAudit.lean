import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.CivilCommercial.Cooperative.MemberVoting

/-!
# 农民专业合作社法第22、30条 · 每次大会的告知与逐人计票
2017-12-27 修订，第74条自 2018-07-01 施行。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_dcc36bd37f5d461d9a6b92618059b212.html
-/

namespace CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CooperativeBallotAudit
open CnLaw CnLaw.Organization CnLaw.Semantics.Cooperative.MemberVoting

@[legal_model, legal_non_action] inductive BallotTerm where
  | meeting | oneEach | basicRight
  | capital | tradeAlternative | charter | mayReceive
  | allocated | inclusiveCap | base | fifth
  | holders | individualCounts | eachOpening | allPresent
  | convene | headcount | twoThirdsMembers
  | majority | amend | merge | divide | dissolve | form | joinFederation | supermajority | higherFloor
  deriving DecidableEq, Repr

@[legal_model] def basicTerms : LegalModel (List BallotTerm) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_021", "2017-12-27"⟩ (.ordinary 22) "1"
    "农民专业合作社成员大会选举和表决，实行一人一票制，成员各享有一票的基本表决权。").literalModel
    "选举和表决按成员逐人计基本票。"
    "仅处理本社成员大会。"
    [.meeting, .oneEach, .basicRight]

@[legal_model] def basicMap : LegalModel.EnumerationMapping basicTerms :=
  basicTerms.mapAtoms [
    ("农民专业合作社成员大会选举和表决，", .meeting),
    ("实行一人一票制，", .oneEach),
    ("成员各享有一票的基本表决权。", .basicRight)]

@[norm_projection] def basicProjection : LegalModel.EnumerationProjection basicTerms :=
  basicMap.statement .procedure "农民专业合作社成员大会"
    (decode := fun text =>
      basicMap.decodeChain ["农民专业合作社成员大会选举和表决，",
        "实行一人一票制，"]
        ("农民专业合作社成员大会" ++ (text.replace "表决实行" "表决，实行") ++ "。"))
    (quantityConstraint := some "一人一票")
    (variants := [(fun s => s.replace "一人一票" "一人两票", none)])
    (wrongActors := ["理事会"])

@[legal_model] def grantTerms : LegalModel (List BallotTerm) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_021", "2017-12-27"⟩ (.ordinary 22) "2"
    "出资额或者与本社交易量（额）较大的成员按照章程规定，可以享有附加表决权。").literalModel
    "出资额或交易量（额）较大者依章程可享附加票。"
    "较大及章程授权由外部查明，资格不产生自动赋票。"
    [.capital, .tradeAlternative, .charter, .mayReceive]

@[legal_model] def grantMap : LegalModel.EnumerationMapping grantTerms :=
  grantTerms.mapAtoms [
    ("出资额", .capital),
    ("或者与本社交易量（额）较大的成员", .tradeAlternative),
    ("按照章程规定，", .charter),
    ("可以享有附加表决权。", .mayReceive)]

@[norm_projection] def grantProjection : LegalModel.EnumerationProjection grantTerms :=
  grantMap.statement .permission "出资额或者与本社交易量（额）较大的成员"
    (decode := fun text =>
      grantMap.decodeChain ["出资额",
        "或者与本社交易量（额）较大的成员",
        "按照章程规定，"]
        ("出资额或者与本社交易量（额）较大的成员" ++ (text.replace "规定享有" "规定，可以享有") ++ "。"))
    (variants := [(fun s => s.replace "按照章程规定" "不依章程", none)])
    (wrongActors := ["理事会"])

@[legal_model] def limitTerms : LegalModel (List BallotTerm) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_021", "2017-12-27"⟩ (.ordinary 22) "2"
    "本社的附加表决权总票数，不得超过本社成员基本表决权总票数的百分之二十。").literalModel
    "全社附加票最高为全社基本票的五分之一。"
    "整数票向下取整，分母包含缺席成员。"
    [.allocated, .inclusiveCap, .base, .fifth]

@[legal_model] def limitMap : LegalModel.EnumerationMapping limitTerms :=
  limitTerms.mapAtoms [
    ("本社的附加表决权总票数，", .allocated),
    ("不得超过", .inclusiveCap),
    ("本社成员基本表决权总票数的", .base),
    ("百分之二十。", .fifth)]

@[norm_projection] def limitProjection : LegalModel.EnumerationProjection limitTerms :=
  limitMap.statement .prohibition "农民专业合作社"
    (decode := fun text =>
      limitMap.decodeChain ["本社的附加表决权总票数，",
        "不得超过",
        "本社成员基本表决权总票数的"]
        ("本社的" ++ (text.replace "总票数不得" "总票数，不得") ++ "。"))
    (quantityConstraint := some "百分之二十")
    (variants := [(fun s => s.replace "百分之二十" "百分之三十", none)])
    (wrongActors := ["理事会"])

@[legal_model] def noticeTerms : LegalModel (List BallotTerm) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_021", "2017-12-27"⟩ (.ordinary 22) "2"
    "享有附加表决权的成员及其享有的附加表决权数，应当在每次成员大会召开时告知出席会议的全体成员。").literalModel
    "每次大会召开时向全体出席成员告知权利人和各自附加票数。"
    "包括缺席权利人的信息，不推断决议效力。"
    [.holders, .individualCounts, .eachOpening, .allPresent]

@[legal_model] def noticeMap : LegalModel.EnumerationMapping noticeTerms :=
  noticeTerms.mapAtoms [
    ("享有附加表决权的成员", .holders),
    ("及其享有的附加表决权数，", .individualCounts),
    ("应当在每次成员大会召开时", .eachOpening),
    ("告知出席会议的全体成员。", .allPresent)]

@[norm_projection] def noticeProjection : LegalModel.EnumerationProjection noticeTerms :=
  noticeMap.statement .duty "农民专业合作社"
    (decode := fun text => do
      let action := "在每次成员大会召开时告知出席会议的全体成员"
      let content ← text.dropPrefix? action
      noticeMap.decodeChain ["享有附加表决权的成员",
        "及其享有的附加表决权数，",
        "应当在每次成员大会召开时"]
        (content.toString ++ "，应当" ++ action ++ "。"))
    (proceduralTiming := some "每次成员大会召开时")
    (variants := [(fun s => s.replace "全体" "部分", none)])
    (wrongActors := ["理事会"])

@[legal_model] def quorumTerms : LegalModel (List BallotTerm) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_021", "2017-12-27"⟩ (.ordinary 30) "1"
    "农民专业合作社召开成员大会，出席人数应当达到成员总数三分之二以上。").literalModel
    "出席人数须达全社成员三分之二，含本数。"
    "按人计，不按票计。"
    [.convene, .headcount, .twoThirdsMembers]

@[legal_model] def quorumMap : LegalModel.EnumerationMapping quorumTerms :=
  quorumTerms.mapAtoms [
    ("农民专业合作社召开成员大会，", .convene),
    ("出席人数应当达到", .headcount),
    ("成员总数三分之二以上。", .twoThirdsMembers)]

@[norm_projection] def quorumProjection : LegalModel.EnumerationProjection quorumTerms :=
  quorumMap.statement .procedure "农民专业合作社成员大会"
    (decode := fun text =>
      quorumMap.decodeChain ["农民专业合作社召开成员大会，",
        "出席人数应当达到"]
        ("农民专业合作社召开成员大会，" ++ text ++ "。"))
    (prerequisites := ["召开成员大会"])
    (quantityConstraint := some "三分之二以上")
    (variants := [(fun s => s.replace "成员总数" "表决权总数", none)])
    (wrongActors := ["理事会"])

@[legal_model] def decisionTerms : LegalModel (List BallotTerm) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_021", "2017-12-27"⟩ (.ordinary 30) "2"
    "成员大会选举或者作出决议，应当由本社成员表决权总数过半数通过；作出修改章程或者合并、分立、解散，以及设立、加入联合社的决议应当由本社成员表决权总数的三分之二以上通过。章程对表决权数有较高规定的，从其规定。").literalModel
    "一般事项严格过半，六类决议至少三分之二，章程更高要求优先。"
    "分母为本社成员表决权总数，限全体附加票均可用于该议题。"
    [.majority, .amend, .merge, .divide, .dissolve, .form, .joinFederation, .supermajority, .higherFloor]

@[legal_model] def decisionMap : LegalModel.EnumerationMapping decisionTerms :=
  decisionTerms.mapAtoms [
    ("成员大会选举或者作出决议，应当由本社成员表决权总数过半数通过；", .majority),
    ("作出修改章程", .amend),
    ("或者合并、", .merge),
    ("分立、", .divide),
    ("解散，", .dissolve),
    ("以及设立、", .form),
    ("加入联合社的决议", .joinFederation),
    ("应当由本社成员表决权总数的三分之二以上通过。", .supermajority),
    ("章程对表决权数有较高规定的，从其规定。", .higherFloor)]

@[norm_projection] def decisionProjection : LegalModel.EnumerationProjection decisionTerms :=
  decisionMap.statement .procedure "农民专业合作社成员大会"
    (decode := fun text =>
      decisionMap.decodeChain ["成员大会选举或者作出决议，应当由本社成员表决权总数过半数通过；",
        "作出修改章程",
        "或者合并、",
        "分立、",
        "解散，",
        "以及设立、",
        "加入联合社的决议",
        "应当由本社成员表决权总数的三分之二以上通过。"]
        ("成员大会" ++ text ++ "。章程对表决权数有较高规定的，从其规定。"))
    (prerequisites := ["成员大会选举或者作出决议"])
    (exceptions := ["章程对表决权数有较高规定的，从其规定"])
    (quantityConstraint := some "过半数；三分之二以上")
    (variants := [(fun s => s.replace "过半数" "半数以上", none)])
    (wrongActors := ["理事会"])

/-- 同一次大会、同一议题，每名在册成员一行。received 是会时收到的去重清单，
none 为证据待核，已证未收到填 some []。yes 为该人投出的赞成票数。 -/
@[legal_model] structure Entry where
  memberId : Nat
  present : Bool
  extra : Nat
  yes : Nat
  received : Option (List (Nat × Nat))
  charter : FactStatus
  capital : FactStatus
  trade : FactStatus

@[legal_model, legal_non_action] inductive Agenda where
  | election | ordinary | amendment | merger | division | dissolution | formation | accession
  deriving DecidableEq, Repr

/-- 从第30条第2款同一原文取议题。一般决议排除后文明列的六类。 -/
@[legal_model] def agendaTerms : LegalModel (List Agenda) :=
  decisionTerms.reading.source.literalModel
    "选举和一般决议适用过半数规则，六类特别决议适用三分之二以上规则。"
    "设立、加入的对象均为联合社。议题由外部查明，章程较高要求另核。"
    [.election, .ordinary, .amendment, .merger, .division, .dissolution, .formation, .accession]

@[legal_model] def agendaMap : LegalModel.EnumerationMapping agendaTerms :=
  agendaTerms.mapAtoms [
    ("选举", .election), ("作出决议", .ordinary), ("修改章程", .amendment),
    ("合并", .merger), ("分立", .division), ("解散", .dissolution),
    ("设立", .formation), ("加入联合社", .accession)]

@[legal_auxiliary "按名册提取全部实际附加票权利人及逐人票数，保留缺席者"]
def register (xs : List Entry) : List (Nat × Nat) :=
  (xs.filter fun x => 0 < x.extra).map fun x => (x.memberId, x.extra)

/-- 从原始名册核对编号与正票数，不以是否出席筛选权利人。 -/
theorem register_mem_iff (xs : List Entry) (id n : Nat) :
    (id, n) ∈ register xs ↔
      ∃ x ∈ xs, x.memberId = id ∧ x.extra = n ∧ 0 < n := by
  simp only [register, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨x, ⟨hx, hp⟩, hi, rfl⟩
    exact ⟨x, hx, hi, rfl, hp⟩
  · rintro ⟨x, hx, hi, rfl, hp⟩
    exact ⟨x, ⟨hx, hp⟩, hi, rfl⟩

@[legal_auxiliary "仅核出席者，清单顺序不影响核对，无权利人时没有人票对需要告知"]
def delivery (required : List (Nat × Nat)) (x : Entry) : FactStatus :=
  if x.present && !required.isEmpty then
    match x.received with
    | none => .undetermined
    | some got => .ofBool (decide (got.Perm required))
  else .established

@[legal_model] def disclosed : LegalModel (List Entry → FactStatus) :=
  ⟨{ source := noticeTerms.reading.source
     methods := [.literal]
     conclusion := "核对本次会时每一出席成员获知的权利人和对应票数，缺席权利人仍在告知内容中。"
     scopeNote := "以完整唯一名册及核实的实际分配为准。无附加票仅表示没有待告知的人票对，不判断是否须声明零票。"
     externalFacts := ["每次大会召开时每位出席者收到的完整信息，证据不全保留待核。"] },
    fun xs => FactStatus.all (xs.map (delivery (register xs)))⟩

theorem disclosure_iff (xs : List Entry) (h : (register xs).isEmpty = false) :
    disclosed.expected xs = .established ↔
      ∀ x ∈ xs, x.present = true →
        ∃ got, x.received = some got ∧ got.Perm (register xs) := by
  change FactStatus.all _ = _ ↔ _
  rw [FactStatus.all_eq_established_iff]
  simp only [List.forall_mem_map]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro _
  cases hp : x.present <;> cases hr : x.received <;>
    simp [delivery, hp, h, hr, FactStatus.ofBool]
  split <;> simp_all

theorem no_pairs (xs : List Entry) (h : (register xs).isEmpty = true) :
    disclosed.expected xs = .established := by
  apply (FactStatus.all_eq_established_iff _).mpr
  simp [delivery, h]

/-- 直接逐行构造应告知内容，零票行跳过，正票行只列一次。 -/
theorem disclosure_from_roster (xs : List Entry) :
    let pairs := xs.foldr (fun x acc =>
      if x.extra = 0 then acc else (x.memberId, x.extra) :: acc) []
    disclosed.expected xs = .established ↔
      pairs = [] ∨ ∀ x ∈ xs, x.present = true →
        ∃ got, x.received = some got ∧ got.Perm pairs := by
  intro pairs
  have eq : pairs = register xs := by
    unfold pairs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases h : x.extra <;> simp [register, h] at ih ⊢ <;> exact ih
  rw [eq]
  cases h : register xs with
  | nil => simp [no_pairs xs (by simp [h])]
  | cons p ps =>
    rw [disclosure_iff xs (by simp [h]), h]
    simp

theorem disclosure_negated_iff (xs : List Entry) :
    disclosed.expected xs = .negated ↔
      (register xs).isEmpty = false ∧ ∃ x ∈ xs, x.present = true ∧
        ∃ got, x.received = some got ∧ ¬ got.Perm (register xs) := by
  change FactStatus.all _ = _ ↔ _
  rw [FactStatus.all_eq_negated_iff]
  simp only [List.mem_map, exists_eq_right]
  cases h : (register xs).isEmpty
  · simp only [true_and]
    apply exists_congr
    intro x
    cases hp : x.present <;> cases hr : x.received <;>
      simp [delivery, hp, h, hr, FactStatus.ofBool]
    split <;> simp_all
  · simp [delivery, h]

theorem mismatch_dominates (xs : List Entry) (x : Entry) (hx : x ∈ xs)
    (hp : x.present = true) (h : (register xs).isEmpty = false)
    (got : List (Nat × Nat)) (hr : x.received = some got)
    (bad : ¬ got.Perm (register xs)) :
    disclosed.expected xs = .negated := by
  exact (disclosure_negated_iff xs).mpr ⟨h, x, hx, hp, got, hr, bad⟩

@[legal_auxiliary "同册按人汇总出席，分别累计全部附加票、出席者附加票和赞成票"]
def tally (xs : List Entry) : Count :=
  let attendees := xs.filter (·.present)
  ⟨xs.length, attendees.length, (xs.map (·.extra)).sum,
    (attendees.map (·.extra)).sum, (xs.map (·.yes)).sum⟩

/-- 逐行核对五项总数。缺席行仍增加成员数及全社附加票，赞成票另经逐人检查。 -/
theorem tally_rows (xs : List Entry) :
    tally xs = xs.foldr (fun x c =>
      ⟨c.members + 1, c.present + (if x.present then 1 else 0),
       x.extra + c.extra, (if x.present then x.extra else 0) + c.presentExtra,
       x.yes + c.yes⟩) (⟨0, 0, 0, 0, 0⟩ : Count) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldr_cons, ← ih]
    cases hp : x.present <;> simp [tally, hp]

@[legal_auxiliary "逐人排除缺席者投票和单人超投，防止用其他成员未投的票抵消"]
def localCheck (x : Entry) : Bool :=
  decide (x.yes ≤ if x.present then 1 + x.extra else 0)

@[legal_auxiliary "只审实际获票人，沿用第22条资格判断"]
def grants (xs : List Entry) : FactStatus :=
  FactStatus.all ((xs.filter fun x => 0 < x.extra).map fun x =>
    eligible.expected x.charter x.capital x.trade)

theorem grant_scope (xs : List Entry) :
    grants xs = .established ↔
      ∀ x ∈ xs, 0 < x.extra → x.charter = .established ∧
        (x.capital = .established ∨ x.trade = .established) := by
  rw [grants, FactStatus.all_eq_established_iff, List.forall_mem_map]
  simp [eligible_iff]

/-- 章程明确不允许，或两种较大条件均被否定，才有明确不合资格的获票人。 -/
theorem grants_negated_iff (xs : List Entry) :
    grants xs = .negated ↔
      ∃ x ∈ xs, 0 < x.extra ∧ (x.charter = .negated ∨
        (x.capital = .negated ∧ x.trade = .negated)) := by
  simp [grants, FactStatus.all_eq_negated_iff, eligible, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, and_assoc]

@[legal_model] def threshold : LegalModel (List Entry → Agenda → Option Nat → Option Bool) :=
  ⟨{ source := decisionTerms.reading.source
     methods := [.literal, .systematic]
     conclusion := "逐人核票并复核获配资格后，按事项套用人数、全社权数和章程较高要求。"
     supporting := [⟨quorumTerms.reading.source, .relatedProvision, "人数单独核。"⟩,
       ⟨basicTerms.reading.source, .relatedProvision, "一人一基本票。"⟩,
       ⟨grantTerms.reading.source, .relatedProvision, "获票资格。"⟩,
       ⟨limitTerms.reading.source, .relatedProvision, "全社附加票上限。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_021", "2017-12-27"⟩ (.ordinary 15) "1.11"
         "（十一）附加表决权的设立、行使方式和行使范围；", .relatedProvision, "按议题核实行使范围。"⟩]
     scopeNote := "限第15条第11项已核且全部附加票均可用于本项。资格未确认或数据冲突暂停。告知另核。"
     assumptions := ["完整名册，限本人投票。普通事项已排除六类特别事项。"]
     externalFacts := ["成员身份、实际分配、出席、有效赞成票、章程最低票数和事项分类。"] },
    fun xs agenda floor =>
      if (xs.map (·.memberId)).Nodup ∧ xs.all localCheck ∧ grants xs = .established then
        meetsThresholds.expected (tally xs)
          (agenda != .ordinary && agenda != .election) floor
      else none⟩

/-- 独立列出六类特别决议，核验所有议题在最终计票中的分流。 -/
theorem agenda_threshold (xs : List Entry) (a : Agenda) (k : Option Nat) :
    threshold.expected xs a k =
      if (xs.map (·.memberId)).Nodup ∧
          (∀ x ∈ xs, x.yes ≤ if x.present then 1 + x.extra else 0) ∧
          (∀ x ∈ xs, 0 < x.extra → x.charter = .established ∧
            (x.capital = .established ∨ x.trade = .established)) then
        meetsThresholds.expected (tally xs)
          (decide (a ∈ [Agenda.amendment, .merger, .division, .dissolution, .formation, .accession])) k
      else none := by
  simp only [threshold, List.all_eq_true, localCheck, decide_eq_true_eq, grant_scope]
  cases a <;> rfl

theorem individual_excess (xs : List Entry) (a : Agenda) (k : Option Nat)
    (x : Entry) (hx : x ∈ xs)
    (bad : (if x.present then 1 + x.extra else 0) < x.yes) :
    threshold.expected xs a k = none := by
  have no : ¬ xs.all localCheck = true := fun h =>
    (Nat.not_le_of_lt bad) (of_decide_eq_true (List.all_eq_true.mp h x hx))
  simp only [threshold]
  exact ite_eq_right (fun h => no h.2.1)

/-- 即便所有出席者全投赞成，缺席者持票过多仍可阻断特别决议。 -/
theorem absent_weight (xs : List Entry) (k : Option Nat)
    (h : 3 * ((tally xs).present + (tally xs).presentExtra) <
      2 * ((tally xs).members + (tally xs).extra)) :
    threshold.expected xs .amendment k ≠ some true := by
  simp only [threshold]
  split
  · intro passed
    obtain ⟨⟨hc, _⟩, ⟨_, hv⟩, _⟩ := (pass_iff _ _ _).mp passed
    simp [consistent] at hc
    change 2 * ((tally xs).members + (tally xs).extra) ≤ 3 * (tally xs).yes at hv
    omega
  · simp

/-- 十名成员中七人出席。1、10 各持一张附加票，第10人缺席。
第1人投两票，第2至7人各投一票。仅改变第2人收到的清单。 -/
@[legal_auxiliary "同票不同告知的十人测试名册"]
private def meeting (second : Option (List (Nat × Nat))) : List Entry :=
  (List.range 10).map fun i =>
    ⟨i+1, decide (i < 7), if i = 0 ∨ i = 9 then 1 else 0,
      if i = 0 then 2 else if i < 7 then 1 else 0,
      if i = 1 then second else some [(1,1),(10,1)],
      .established, .negated, .established⟩

/-- 对任意第二人的收悉证据，样例名册出席者均为一至七号。 -/
theorem meeting_attendees (receipt : Option (List (Nat × Nat))) :
    ((meeting receipt).filter (·.present)).map (·.memberId) = [1, 2, 3, 4, 5, 6, 7] := rfl

/-- 告知公开模型的法源和投影的会时要求。 -/
theorem disclosure_source :
    disclosed.reading.source.provision =
      ⟨.registered "cn_03_021", "2017-12-27", .ordinary 22, "2"⟩ ∧
    noticeProjection.proceduralTiming = some "每次成员大会召开时" := ⟨rfl, rfl⟩

/-- 计票公开模型的主引、各项附引和同款两句的区分。 -/
theorem threshold_sources :
    let atLaw := fun (n : Nat) (p : String) =>
      (⟨.registered "cn_03_021", "2017-12-27", .ordinary n, p⟩ : LawSource.Provision)
    threshold.reading.source.provision = atLaw 30 "2" ∧
    threshold.reading.supporting.map (·.source.provision) =
      [atLaw 30 "1", atLaw 22 "1", atLaw 22 "2", atLaw 22 "2", atLaw 15 "1.11"] ∧
    (threshold.reading.supporting.map (·.source.quotation)).extract 2 4 =
      ["出资额或者与本社交易量（额）较大的成员按照章程规定，可以享有附加表决权。",
       "本社的附加表决权总票数，不得超过本社成员基本表决权总票数的百分之二十。"] := ⟨rfl, rfl, rfl⟩

/-- 公开计票输出直接绑定原始名册的逐行汇总和逐人核验。 -/
theorem threshold_from_rows (xs : List Entry) (a : Agenda) (k : Option Nat) :
    threshold.expected xs a k =
      if (xs.map (·.memberId)).Nodup ∧
          (∀ x ∈ xs, x.yes ≤ if x.present then 1 + x.extra else 0) ∧
          (∀ x ∈ xs, 0 < x.extra → x.charter = .established ∧
            (x.capital = .established ∨ x.trade = .established)) then
        meetsThresholds.expected (xs.foldr (fun x c =>
          ⟨c.members + 1, c.present + (if x.present then 1 else 0),
           x.extra + c.extra, (if x.present then x.extra else 0) + c.presentExtra,
           x.yes + c.yes⟩) (⟨0, 0, 0, 0, 0⟩ : Count))
          (decide (a ∈ [Agenda.amendment, .merger, .division, .dissolution, .formation, .accession])) k
      else none := by
  rw [agenda_threshold, tally_rows]

theorem notice_contrasts :
    disclosed.expected (meeting (some [(10,1),(1,1)])) = .established ∧
    disclosed.expected (meeting (some [(1,2)])) = .negated ∧
    disclosed.expected (meeting (some [(1,1)])) = .negated ∧
    disclosed.expected (meeting none) = .undetermined := by decide

/-- 仅缺席的10号持两张附加票。只把会时告知的两票改为一票。 -/
theorem absent_holder_notice :
    let roster := fun (reported : Nat) =>
      (List.range 10).map fun i =>
        (⟨i+1, decide (i < 7), if i = 9 then 2 else 0, 0,
          if i < 7 then some [(10, reported)] else none,
          .established, .negated, .established⟩ : Entry)
    disclosed.expected (roster 2) = .established ∧
    disclosed.expected (roster 1) = .negated := by decide

theorem charter_contrasts :
    threshold.expected (meeting none) .accession (some 8) = some true ∧
    threshold.expected (meeting none) .accession (some 9) = some false ∧
    threshold.expected (meeting none) .accession none = none := by decide

/-- 出席者不变。把第1人的附加票改配给缺席的第10人，七张赞成票仍过半，
但即使出席者全部赞成，也已无法达到特别多数。 -/
theorem absent_holder_shift :
    let xs := (meeting none).map fun x =>
      if x.memberId = 1 then { x with extra := 0, yes := 1 }
      else if x.memberId = 10 then { x with extra := 2 } else x
    threshold.expected xs .election (some 0) = some true ∧
    threshold.expected xs .amendment none = some false ∧
    threshold.expected (xs.map fun x => if x.memberId = 2 then { x with yes := 0 } else x)
      .ordinary (some 0) = some false := by decide

/-- 第1人多投一票，第2人少投一票，汇总数完全不变。 -/
theorem hidden_excess :
    let xs := meeting (some [(1,1),(10,1)])
    let ys := xs.map fun x =>
      { x with yes := if x.memberId = 1 then 3 else if x.memberId = 2 then 0 else x.yes }
    tally ys = tally xs ∧ threshold.expected xs .merger (some 0) = some true ∧
      threshold.expected ys .merger (some 0) = none := by
  exact ⟨rfl, by decide, by decide⟩

end CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CooperativeBallotAudit
