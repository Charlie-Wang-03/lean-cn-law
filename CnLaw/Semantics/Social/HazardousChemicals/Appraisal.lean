import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国危险化学品安全法》鉴定分工、目录转办和逐行为责任
2025-12-27 通过，依第127条自 2026-05-01 施行。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2026/art_4e160e51cc134696a183a5f531f097e5.html

先核时点、事项和特别规定（第2、121、122、126条）。第124条针对化学品，
不得预设已列目录。鉴定启动、依据结果办理、行为发生可分属不同时点。
第120条接受任一违反本法的来源，末节仅统计来自第124条第2款的路径。
-/
namespace CnLaw.Semantics.Social.HazardousChemicals.Appraisal

open CnLaw CnLaw.LawSource CnLaw.Organization CnLaw.LegalModel
open CnLaw.Organization.FactStatus

/-- 第124条第1款的鉴定对象，依次为物理危险性、生态环境危害性、毒理特性。 -/
@[legal_model, legal_non_action] inductive Aspect where
  | physical | ecological | toxicological
  deriving DecidableEq

/-- 仅标识本句中国务院三类主管部门的分工位置，不推断具体机构身份。 -/
@[legal_model, legal_non_action] inductive Portfolio where
  | emergency | environment | health
  deriving DecidableEq

@[legal_model] def assignments : LegalModel (List (Portfolio × Aspect)) :=
  (SourceText.inEdition ⟨"cn_06_030", "2025-12-27"⟩ (.ordinary 124) "1"
    "化学品的危险特性尚未确定的，由国务院应急管理、生态环境、卫生健康部门分别负责组织对该化学品的物理危险性、生态环境危害性、毒理特性进行鉴定。").literalModel
    "按“分别”依次配对，危险特性尚未确定时由对应部门负责组织鉴定。"
    "只核本句分工，不推定部门亲自鉴定、履职完毕或部分已有结论时须重新鉴定。"
    [(.emergency, .physical), (.environment, .ecological), (.health, .toxicological)]
    (assumptions := ["以本句共同前提启动分工。部分鉴定时前提是否仍成立须另核。"])
    (externalFacts := ["在鉴定启动判断时该化学品的危险特性是否尚未确定。"])

/-- 从配对表取出主体序列。共用的国务院、部门依原文位置保留。 -/
@[legal_model] def portfolios : LegalModel (List Portfolio) :=
  assignments.withExpected (assignments.expected.map Prod.fst)

@[legal_model] def offices : EnumerationMapping portfolios :=
  portfolios.mapAtoms [("化学品的危险特性尚未确定的，由国务院应急管理", .emergency),
    ("生态环境", .environment), ("卫生健康部门", .health)]

@[norm_projection] def officeCheck : EnumerationProjection portfolios :=
  offices.subject .authority "分别负责组织对化学品的物理危险性、生态环境危害性、毒理特性进行鉴定"
    (decode := fun text => do
      guard (text == "国务院应急管理、生态环境、卫生健康部门")
      offices.decodeSplit "、" "化学品的危险特性尚未确定的，由" "" text)
    (prerequisites := ["化学品的危险特性尚未确定"])
    (territorialScope := some "尚未确定危险特性的化学品鉴定")

@[legal_model] def aspects : EnumerationMapping assignments :=
  assignments.mapAtoms [("分别负责组织对该化学品的物理危险性", (.emergency, .physical)),
    ("生态环境危害性", (.environment, .ecological)), ("毒理特性进行鉴定", (.health, .toxicological))]

@[norm_projection] def aspectCheck : EnumerationProjection assignments :=
  aspects.statement .authority "国务院应急管理、生态环境、卫生健康部门"
    (decode := fun text => do
      guard (text == "分别负责组织对化学品的物理危险性、生态环境危害性、毒理特性进行鉴定")
      aspects.decodeStrippedSplit "、" "分别负责组织对化学品的" "" "分别负责组织对该化学品的" "" text)
    (variants := [(fun _ => "分别负责组织对化学品的生态环境危害性、物理危险性、毒理特性进行鉴定", none)])
    (prerequisites := ["化学品的危险特性尚未确定"])
    (territorialScope := some "尚未确定危险特性的化学品鉴定")

@[legal_model] def organize : LegalModel (FactStatus → Portfolio → Aspect → FactStatus) :=
  assignments.withExpected fun pending office aspect =>
    pending.and (ofBool (decide ((office, aspect) ∈ assignments.expected)))

theorem art124_assignment (u : FactStatus) (d : Portfolio) (a : Aspect) :
    organize.expected u d a =
      match d, a with
      | .emergency, .physical | .environment, .ecological | .health, .toxicological => u
      | _, _ => .negated := by
  cases d <;> cases a <;> cases u <;> rfl

/-- 条、款组成办理依据，目的地不表示已完成调整。 -/
@[legal_model] def destination : LegalModel (List (ArticleId × Nat)) :=
  (assignments.reading.source.atPosition (.ordinary 124) "1"
    "根据鉴定结果需要调整危险化学品目录的，依照本法第三条第二款的规定办理。").literalModel
    "就本款鉴定结果需要调整时，转第3条第2款规定的目录程序。"
    "不推出自动列入或固定调整期限。结果尚不存在与未取得证据须分开。"
    [(.ordinary 3, 2)] (methods := [.literal, .systematic])
    (supporting := [.related (assignments.reading.source.atPosition (.ordinary 3) "2"
      "国家建立健全危险化学品目录管理制度。危险化学品目录，由国务院应急管理部门会同工业和信息化、公安、生态环境、交通运输、农业农村、卫生健康、海关、市场监督管理、铁路、民用航空等部门，根据化学品危险特性的鉴定和分类标准确定、公布，并适时调整。")
      "国务院应急管理部门会同有关部门依标准确定、公布并适时调整目录。"])
    (externalFacts := ["同一化学品的相关鉴定结果及由此产生的调整必要性。"])

@[legal_model] def referenceTerms : EnumerationMapping destination :=
  destination.mapSingleExplicit "根据鉴定结果需要调整危险化学品目录的，依照本法第三条第二款的规定办理"
    [(.ordinary 3, 2)]

@[norm_projection] def referenceCheck : EnumerationProjection destination :=
  referenceTerms.statement .procedure "有关部门"
    (prerequisites := ["根据鉴定结果需要调整危险化学品目录"])
    (territorialScope := some "危险化学品目录调整")

/-- 外层 none 表示结果是否存在待核，some none 表示已核实尚无结果。
有结果时仅此时输入其所示的调整必要性。 -/
@[legal_model] def referral : LegalModel (Option (Option FactStatus) → FactStatus) :=
  destination.withExpected fun
    | none => .undetermined
    | some none => .negated
    | some (some needed) => needed

theorem art124_referral (r : Option (Option FactStatus)) :
    (referral.expected r = .established ↔ r = some (some .established)) ∧
    (referral.expected r = .negated ↔ r = some none ∨ r = some (some .negated)) ∧
    (referral.expected r = .undetermined ↔ r = none ∨ r = some (some .undetermined)) := by
  rcases r with _ | (_ | n)
  · decide
  · decide
  · cases n <;> decide

/-- 第124条第2款的五类明列活动及“等”留下的开放范围。 -/
@[legal_model, legal_action] inductive Activity where
  | production | storage | use | operation | transport | other
  deriving DecidableEq

@[legal_model] def activities : LegalModel (List Activity) :=
  (assignments.reading.source.atPosition (.ordinary 124) "2"
    "化学品的危险特性尚未确定的，任何单位和个人不得擅自从事该化学品的生产、储存、使用、经营、运输等活动。").literalModel
    "任何单位和个人均受约束。行为时危险特性尚未确定且活动在范围内，禁止擅自从事。实际擅自实施才构成违反。"
    "未发生不解除禁令。试生产是否擅自、其他活动是否属于等列范围均须核实。"
    [.production, .storage, .use, .operation, .transport, .other]
    (externalFacts := ["行为时危险特性尚未确定、活动归属、擅自性及发生情况各自认定。"])

@[legal_model] def activityTerms : EnumerationMapping activities :=
  activities.mapAtoms [("化学品的危险特性尚未确定的，任何单位和个人不得擅自从事该化学品的生产", .production), ("储存", .storage), ("使用", .use),
    ("经营", .operation), ("运输", .transport), ("等活动", .other)]

@[norm_projection] def activityCheck : EnumerationProjection activities :=
  activityTerms.statement .prohibition "任何单位和个人"
    (decode := fun text => do
      let core ← text.dropSuffix? "等活动"
      let named ← activityTerms.decodeSplit "、" "化学品的危险特性尚未确定的，任何单位和个人" "" core.toString
      let residual ← activityTerms.decode "等活动"
      return named ++ residual)
    (variants := [(fun _ => "不得擅自从事该化学品的生产、储存、使用、运输等活动", some false),
      (fun _ => "不得擅自从事该化学品的生产、储存、使用、经营、运输活动", none)])
    (prerequisites := ["化学品的危险特性尚未确定"])
    (territorialScope := some "危险特性尚未确定的化学品")

/-- 共享词表只表示“从事”，具体活动类别仍由本条区分。 -/
@[legal_model] def conduct : LegalModel (Activity → List Shared.ActionVocabulary.Action) :=
  activities.withExpected (fun _ => [.conduct])
    "各项均受同一动词从事支配，抽象动词不决定活动归属。"

/-- pendingAtAct 否表示已确定，未取得证据应填待核。每行限同一主体、物质、时点和行为。
otherCovered 仅供其他活动使用。两项构成必须分别来自同一行为的外部判断。 -/
@[legal_model] structure Event where
  activity : Activity
  otherCovered : FactStatus
  pendingAtAct : FactStatus
  unauthorized : FactStatus
  occurred : FactStatus
  publicOrder : FactStatus
  criminal : FactStatus

/-- 明列活动按第124条第2款的活动表核对。“等”只标记开放范围，具体归属另核。 -/
@[legal_model] def prohibition : LegalModel (Event → FactStatus) :=
  activities.withExpected fun e => e.pendingAtAct.and
    (match e.activity with
     | .other => e.otherCovered
     | a => ofBool (decide (a ∈ activities.expected)))

@[legal_model] def violation : LegalModel (Event → FactStatus) :=
  activities.withExpected fun e => (prohibition.expected e).and (e.unauthorized.and e.occurred)

theorem art124_prohibition (e : Event) :
    prohibition.expected e = match e.activity with
      | .production | .storage | .use | .operation | .transport => e.pendingAtAct
      | .other => e.pendingAtAct.and e.otherCovered := by
  cases e with
  | mk a s u w o p c => cases a <;> cases u <;> rfl

/-- 第120条的两种法律后果。 -/
@[legal_model, legal_non_action] inductive Consequence where
  | publicOrderPenalty | criminalLiability
  deriving DecidableEq

@[legal_model] def consequences : LegalModel (List Consequence) :=
  (assignments.reading.source.atPosition (.ordinary 120) "1"
    "违反本法规定，构成违反治安管理行为的，依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。").literalModel
    "违反本法是共同前提。同一行为另构成治安违法或犯罪，分别衔接治安管理处罚或追究刑事责任。"
    "不限违反条款。只核各自衔接条件，不判断并罚、罪名、处罚幅度或其他罚则。"
    [.publicOrderPenalty, .criminalLiability]
    (externalFacts := ["违反本法的事实以及同一行为各自满足治安违法、犯罪构成的情况。"])

@[legal_model] def consequenceTerms : EnumerationMapping consequences :=
  consequences.mapAtoms [("违反本法规定，构成违反治安管理行为的，依法给予治安管理处罚", .publicOrderPenalty),
    ("构成犯罪的，依法追究刑事责任", .criminalLiability)]

@[norm_projection] def consequenceCheck : EnumerationProjection consequences :=
  consequenceTerms.statement .penalty "违反本法规定的行为人"
    (decode := consequenceTerms.decodeSplit "；" "违反本法规定，" "")
    (prerequisites := ["违反本法规定，构成违反治安管理行为或者构成犯罪"])

/-- 参数依次为违反本法、构成治安违法、构成犯罪以及所问后果。 -/
@[legal_model] def liability :
    LegalModel (FactStatus → FactStatus → FactStatus → Consequence → FactStatus) :=
  consequences.withExpected fun breach p c branch =>
    breach.and (match branch with | .publicOrderPenalty => p | .criminalLiability => c)

theorem art120_branches (b p c : FactStatus) :
    liability.expected b p c .publicOrderPenalty = b.and p ∧
    liability.expected b p c .criminalLiability = b.and c := by
  exact ⟨rfl, rfl⟩

theorem art120_conditions (b p c : FactStatus) (branch : Consequence) :
    let f := if branch = .publicOrderPenalty then p else c
    let out := liability.expected b p c branch
    (out = .established ↔ b = .established ∧ f = .established) ∧
    (out = .negated ↔ b = .negated ∨ f = .negated) ∧
    (out = .undetermined ↔ (b = .undetermined ∧ f ≠ .negated) ∨
      (b ≠ .negated ∧ f = .undetermined)) := by
  cases branch <;> cases b <;> cases p <;> cases c <;> decide

/-- none 只问违反，some 另问第120条所选分支。本专题的否定只排除此来源。 -/
@[legal_model] def route : LegalModel (Event → Option Consequence → FactStatus) :=
  LegalModel.literal activities.reading.source
    "按同一行为先核禁令违反，再接第120条相应构成。清单仅查询是否存在这样的行为。"
    "逐主体、逐化学品归集。先核连续或复合行为能否拆分。未穷尽时未列行为待核。"
    (fun e q => match q with
      | none => violation.expected e
      | some k => liability.expected (violation.expected e) e.publicOrder e.criminal k)
    (methods := [.literal, .systematic])
    (supporting := [consequences.asRelatedSupport "仅代入本条禁令违反，其他来源另查。"])
    (externalFacts := ["每一行为的范围、事实与外部构成及清单是否穷尽。"])

@[legal_model] def review : LegalModel (List Event → FactStatus → Option Consequence → FactStatus) :=
  route.withExpected fun xs complete q =>
    (FactStatus.any (xs.map fun e => route.expected e q)).or
      (match complete with | .established => .negated | _ => .undetermined)

/-- 从事实字段独立列出每种询问必须核实的条件，供补证时定位。 -/
@[legal_model] def conditions : LegalModel (Event → Option Consequence → List FactStatus) :=
  route.withExpected fun e q =>
    [e.pendingAtAct] ++
    (match e.activity with
     | .other => [e.otherCovered]
     | .production | .storage | .use | .operation | .transport => []) ++
    [e.unauthorized, e.occurred] ++
    (match q with
     | none => []
     | some .publicOrderPenalty => [e.publicOrder]
     | some .criminalLiability => [e.criminal])

theorem art124_no_act (e : Event) (h : e.occurred = .negated) :
    violation.expected e = .negated := by
  change (prohibition.expected e).and (e.unauthorized.and e.occurred) = .negated
  rw [h, and_negated, and_negated]

theorem art124_event (e : Event) (q : Option Consequence) :
    (route.expected e q = .established ↔ ∀ s ∈ conditions.expected e q, s = .established) ∧
    (route.expected e q = .negated ↔ ∃ s ∈ conditions.expected e q, s = .negated) := by
  rcases e with ⟨a,s,u,w,o,p,c⟩
  rcases q with _ | (_ | _) <;> cases a <;>
    simp [route, violation, art124_prohibition, conditions, liability, LegalModel.literal,
      LegalModel.withExpected, and_eq_established_iff, and_eq_negated_iff,
      and_assoc, or_assoc, eq_comm (a := negated)]

theorem art124_witness (xs : List Event) (x : FactStatus) (q : Option Consequence) :
    review.expected xs x q = .established ↔
      ∃ e ∈ xs, ∀ s ∈ conditions.expected e q, s = .established := by
  cases x <;> simp [review, LegalModel.withExpected, or_eq_established_iff,
    any_eq_established_iff, List.mem_map, (art124_event _ _).1]

theorem art124_exclusion (xs : List Event) (x : FactStatus) (q : Option Consequence) :
    review.expected xs x q = .negated ↔ x = .established ∧
      ∀ e ∈ xs, ∃ s ∈ conditions.expected e q, s = .negated := by
  cases x <;> simp [review, LegalModel.withExpected, or_eq_negated_iff,
    any_eq_negated_iff, (art124_event _ _).2]

theorem art124_pending (xs : List Event) (x : FactStatus) (q : Option Consequence) :
    review.expected xs x q = .undetermined ↔
      (¬ ∃ e ∈ xs, ∀ s ∈ conditions.expected e q, s = .established) ∧
      ¬ (x = .established ∧ ∀ e ∈ xs, ∃ s ∈ conditions.expected e q, s = .negated) := by
  rw [← art124_witness, ← art124_exclusion]
  cases review.expected xs x q <;> decide

/-- 已证违反时，两条路径仍分别取决于自身的构成。 -/
theorem art124_external (e : Event) (h : violation.expected e = .established) :
    route.expected e (some .publicOrderPenalty) = e.publicOrder ∧
    route.expected e (some .criminalLiability) = e.criminal := by
  change (violation.expected e).and e.publicOrder = e.publicOrder ∧
    (violation.expected e).and e.criminal = e.criminal
  rw [h, established_and, established_and]
  exact ⟨rfl, rfl⟩

/-- 同一主体生产和运输，生产违反但不构成治安违法，运输的擅自性须单独核实。
即使已证有违反且有治安构成，也不能跨行为拼接。 -/
theorem art124_no_splicing (w : FactStatus) :
    let xs : List Event :=
      [⟨.production, .undetermined, .established, .established, .established, .negated, .undetermined⟩,
       ⟨.transport, .undetermined, .established, w, .established, .established, .negated⟩]
    review.expected xs .established none = .established ∧
    review.expected xs .established (some .publicOrderPenalty) = w ∧
    review.expected xs .established (some .criminalLiability) = .undetermined ∧
    review.expected xs .undetermined (some .publicOrderPenalty) = w.or .undetermined := by
  cases w <;> decide

end CnLaw.Semantics.Social.HazardousChemicals.Appraisal
