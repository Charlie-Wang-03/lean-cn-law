import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Procedural.CivilProcedure.EnforcementObjection

/-!
《最高人民法院关于人民法院办理执行异议和复议案件若干问题的规定》
法释〔2015〕10号，依照法释〔2020〕21号修正，修正本自 2021-01-01 施行。
https://www.court.gov.cn/fabu/xiangqing/282661.html
本文限 2025-07-24 起适用法释〔2025〕10号的通常程序。
https://www.court.gov.cn/zixun/xiangqing/471731.html
旧民诉法第225、227条分别对应2023年修正本第236、238条。
https://ipc.court.gov.cn/zh-cn/news/view-6231.html
-/
namespace CnLaw.Semantics.MixedObjection

open CnLaw Organization EnforcementObjection

@[legal_model, legal_non_action] inductive Track where
  | asset | conduct
  deriving DecidableEq, Repr

/-- 同一案外人的两项请求。行为异议的依据待核包括尚不能归入任一款的情形。 -/
@[legal_model, legal_non_action] inductive Request where
  | exclusion
  | act (basedOnSubstantiveRight : FactStatus)
  deriving DecidableEq

@[legal_model] def reviewTrack : LegalModel (Request → Option Track) :=
  ⟨{ source := ⟨⟨.pending "spc-enforcement-objection-review"
        "最高人民法院关于人民法院办理执行异议和复议案件若干问题的规定",
        "2021-01-01", 8, "1"⟩,
        "案外人基于实体权利既对执行标的提出排除执行异议又作为利害关系人提出执行行为异议的，人民法院应当依照民事诉讼法第二百二十七条规定进行审查。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.pending "spc-enforcement-objection-review"
       "最高人民法院关于人民法院办理执行异议和复议案件若干问题的规定",
       "2021-01-01", 8, "2"⟩,
       "案外人既基于实体权利对执行标的提出排除执行异议又作为利害关系人提出与实体权利无关的执行行为异议的，人民法院应当分别依照民事诉讼法第二百二十七条和第二百二十五条规定进行审查。"⟩,
       .relatedProvision, "行为异议与实体权利无关时分开审查。"⟩]
     conclusion := "排除请求走标的程序。行为异议同基于实体权利时一并按标的程序审查，无关时走行为程序。"
     scopeNote := "限案外人基于实体权利提出排除请求，同时以利害关系人身份提出行为异议。"
     externalFacts := ["主体资格和请求依据。否定专指已查明无关，不能归类时保留待核。"] },
   fun
   | .exclusion | .act .established => some .asset
   | .act .negated => some .conduct
   | .act .undetermined => none⟩

theorem allocation (b : FactStatus) :
    reviewTrack.expected .exclusion = some .asset ∧
    (reviewTrack.expected (.act b) = some .asset ↔ b = .established) ∧
    (reviewTrack.expected (.act b) = some .conduct ↔ b = .negated) ∧
    (reviewTrack.expected (.act b) = none ↔ b = .undetermined) := by
  cases b <;> simp [reviewTrack]

/-- 程序按第八条所引旧条号标识，第二款同时列明两条路径。 -/
@[legal_model] def tracks : LegalModel (List Track) :=
  ⟨{ reviewTrack.reading with
     conclusion := "第二百二十七条为标的审查程序，第二百二十五条为行为审查程序。" },
   [.asset, .conduct]⟩

@[legal_model] def trackTerms : LegalModel.EnumerationMapping tracks :=
  { entries := [("第二百二十七条", [.asset]), ("第二百二十五条", [.conduct])] }

@[legal_model] def requests : LegalModel (List Request) :=
  ⟨{ reviewTrack.reading with
     conclusion := "两类异议按请求内容区分。行为异议另记依据是否与排除请求同属该实体权利的证据状态。" },
   [.exclusion, .act .established, .act .negated, .act .undetermined]⟩

@[legal_model] def requestTerms : LegalModel.EnumerationMapping requests :=
  { entries := [("排除执行异议", [.exclusion]),
                ("执行行为异议", [.act .established, .act .negated, .act .undetermined])] }

/-- 第十五条再次异议所针对的对象，独立于第八条审查程序。 -/
@[legal_model, legal_non_action] inductive RepeatKind where
  | asset | conduct
  deriving DecidableEq

/-- 前次同一主体申请的处理情况。只申请撤回，尚未经准许，不等于已撤回。 -/
@[legal_model, legal_non_action] inductive Prior where
  | withdrawn | rejectedByRuling | other | unknown
  deriving DecidableEq

@[legal_model] def repeatBar :
    LegalModel (RepeatKind → Prior → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := reviewTrack.reading.source.atPosition 15 "1"
       "当事人、利害关系人对同一执行行为有多个异议事由，但未在异议审查过程中一并提出，撤回异议或者被裁定驳回异议后，再次就该执行行为提出异议的，人民法院不予受理。"
     methods := [.literal]
     supporting := [⟨reviewTrack.reading.source.atPosition 15 "2"
       "案外人撤回异议或者被裁定驳回异议后，再次就同一执行标的提出异议的，人民法院不予受理。",
       .relatedProvision, "案外人再次对同一标的提出异议不另问事由数量或是否一并提出。"⟩]
     conclusion := "撤回或被裁定驳回后再提，同一标的即受限，同一行为还须多事由未一并提出。"
     scopeNote := "仅判断第十五条的不予受理事由。按再次提出的异议种类和身份分别核对，不以审查程序替代异议种类。"
     externalFacts := ["前次结果、行为或标的同一性、同一行为有多个事由、前次审查中未一并提出。"] },
   fun kind prior same multiple omitted =>
     let ended := match prior with
       | .withdrawn | .rejectedByRuling => FactStatus.established
       | .other => .negated
       | .unknown => .undetermined
     match kind with
     | .asset => ended.and same
     | .conduct => (ended.and same).and (multiple.and omitted)⟩

@[legal_model] def repeatKinds : LegalModel (List RepeatKind) :=
  ⟨{ repeatBar.reading with
     conclusion := "第一款核对执行行为，第二款核对执行标的。同一性另查。" },
   [.conduct, .asset]⟩

@[legal_model] def repeatTerms : LegalModel.EnumerationMapping repeatKinds :=
  { entries := [("同一执行行为", [.conduct]), ("同一执行标的", [.asset])] }

/-- 词项指向整个前次结果条件。后两值是对该条件的否定与待核，均非法条另列的处分。 -/
@[legal_model] def priorStates : LegalModel (List Prior) :=
  ⟨{ repeatBar.reading with
     conclusion := "撤回、被裁定驳回分别满足前次结果条件。已查明两者均非与尚不能确定分记。" },
   [.withdrawn, .rejectedByRuling, .other, .unknown]⟩

@[legal_model] def priorTerms : LegalModel.EnumerationMapping priorStates :=
  { entries := [("撤回异议或者被裁定驳回异议后", [.withdrawn, .rejectedByRuling, .other, .unknown])] }

theorem barred_iff (k : RepeatKind) (p : Prior) (s m o : FactStatus) :
    repeatBar.expected k p s m o = .established ↔
    (p = .withdrawn ∨ p = .rejectedByRuling) ∧ s = .established ∧
      (k = .asset ∨ (m = .established ∧ o = .established)) := by
  cases k <;> cases p <;> simp [repeatBar, FactStatus.and_eq_established_iff]

theorem no_bar_iff (k : RepeatKind) (p : Prior) (s m o : FactStatus) :
    repeatBar.expected k p s m o = .negated ↔
    p = .other ∨ s = .negated ∨ (k = .conduct ∧ (m = .negated ∨ o = .negated)) := by
  cases k <;> cases p <;> simp [repeatBar, FactStatus.and_eq_negated_iff]

theorem pending_bar_iff (k : RepeatKind) (p : Prior) (s m o : FactStatus) :
    repeatBar.expected k p s m o = .undetermined ↔
    ¬ ((p = .withdrawn ∨ p = .rejectedByRuling) ∧ s = .established ∧
       (k = .asset ∨ (m = .established ∧ o = .established))) ∧
    ¬ (p = .other ∨ s = .negated ∨ (k = .conduct ∧ (m = .negated ∨ o = .negated))) := by
  rw [← barred_iff, ← no_bar_iff]
  cases repeatBar.expected k p s m o <;> simp

/-- 反例族：将两款一概按同一对象处理，会误拦没有多个事由的行为异议。 -/
theorem repeat_difference (o : FactStatus) :
    repeatBar.expected .asset .withdrawn .established .negated o = .established ∧
    repeatBar.expected .conduct .withdrawn .established .negated o = .negated := by
  exact ⟨rfl, rfl⟩

/-- 行为异议即使按标的程序审查，再次质疑同一行为也仍须核对第一款的事由条件。 -/
theorem conduct_under_asset_review (o : FactStatus) :
    reviewTrack.expected (.act .established) = some .asset ∧
    repeatBar.expected .conduct .withdrawn .established .negated o = .negated ∧
    repeatBar.expected .asset .withdrawn .established .negated o = .established :=
  ⟨rfl, (repeat_difference o).2, (repeat_difference o).1⟩

/-- 其余要件齐备时，前次结果缺证不能当作已排除。 -/
theorem prior_evidence (k : RepeatKind) :
    repeatBar.expected k .unknown .established .established .established = .undetermined ∧
    repeatBar.expected k .other .established .established .established = .negated := by
  cases k <;> exact ⟨rfl, rfl⟩

/-- 告知所依据的是实际裁定程序。通常期限从各自裁定送达起算，送达日为零。 -/
@[legal_model] def notice : LegalModel (Track → Route × Nat) :=
  ⟨{ source := reviewTrack.reading.source.atPosition 16 "1"
       "人民法院依照民事诉讼法第二百二十五条规定作出裁定时，应当告知相关权利人申请复议的权利和期限。"
     methods := [.literal, .systematic]
     supporting := [⟨reviewTrack.reading.source.atPosition 16 "2"
       "人民法院依照民事诉讼法第二百二十七条规定作出裁定时，应当告知相关权利人提起执行异议之诉的权利和期限。",
       .relatedProvision, "标的裁定告知诉权和期限。"⟩]
     conclusion := "依现行民诉法第236、238条及法释〔2025〕10号第一条，分别告知向上一级法院复议十日、向作出裁定的执行法院起诉十五日。"
     scopeNote := "限前两款相关权利人。告知不推定诉请适格，认为原判决、裁定错误另循审判监督。"
     assumptions := ["通常期间，不计算节假日顺延或期间耽误后的救济。"] },
   fun
   | .conduct => (.reconsiderOneLevelUp, 10)
   | .asset => (.sueAtRulingCourt, 15)⟩

theorem notice_fields (t : Track) :
    (notice.expected t).1 = (if t = .asset then .sueAtRulingCourt else .reconsiderOneLevelUp) ∧
    (notice.expected t).2 = (if t = .asset then 15 else 10) := by
  cases t <;> simp [notice]

theorem conduct_service (e : Option Extent) (change : Bool) (d : Nat) :
    route (.conduct e change) .contestsConduct d =
      some (if d ≤ (notice.expected .conduct).2 then (notice.expected .conduct).1 else .expired) :=
  rfl

theorem asset_service (h v x : Bool) (d : Nat) :
    let a := Objection.asset h v x
    route a (adverseClaim a) d =
      some (if d ≤ (notice.expected .asset).2 then (notice.expected .asset).1 else .expired) ∧
    route a .originalError d = some .trialSupervision := by
  cases h <;> cases v <;> cases x <;> simp [route, adverseClaim, rule, notice] <;> rfl

/-- 正确分流后，行为请求的告知随其依据而变。待核时不预选救济。 -/
theorem notice_after_allocation (b : FactStatus) :
    (reviewTrack.expected .exclusion).map notice.expected = some (.sueAtRulingCourt, 15) ∧
    (reviewTrack.expected (.act b)).map notice.expected =
      match b with
      | .established => some (.sueAtRulingCourt, 15)
      | .negated => some (.reconsiderOneLevelUp, 10)
      | .undetermined => none := by
  cases b <;> exact ⟨rfl, rfl⟩

/-- 分别送达时不能拿一份裁定的送达日替代另一份。 -/
theorem split_windows (b : FactStatus) (da dc : Nat) :
    (reviewTrack.expected (.act b) = some .conduct ∧
     da ≤ (notice.expected .asset).2 ∧ (notice.expected .conduct).2 < dc) ↔
      b = .negated ∧ da ≤ 15 ∧ 11 ≤ dc := by
  rw [(allocation b).2.2.1]
  rfl

/-- 上一级法院已进入复议审查。仅判断本项撤销异议裁定并发回原裁定法院重新作出裁定的义务。 -/
@[legal_model] def freshRuling : LegalModel (Request → Option Track → FactStatus) :=
  ⟨{ source := reviewTrack.reading.source.atPosition 23 "1.5"
       "（五）异议裁定对应当适用民事诉讼法第二百二十七条规定审查处理的异议，错误适用民事诉讼法第二百二十五条规定审查处理的，裁定撤销异议裁定，发回作出裁定的人民法院重新作出裁定。"
     methods := [.literal, .systematic]
     supporting := [⟨reviewTrack.reading.source, .relatedProvision, "双重异议逐项确定应适用的程序。"⟩]
     conclusion := "仅在应按标的审查而实际按行为审查时触发第五项。"
     scopeNote := "不从反向误用推出同一后果，不判断其他复议事由或发回重新审查。"
     externalFacts := ["原裁定对该项请求实际适用的程序，缺证时待核。"] },
   fun r actual =>
     match reviewTrack.expected r, actual with
     | some .conduct, _ | _, some .asset => .negated
     | some .asset, some .conduct => .established
     | _, _ => .undetermined⟩

theorem remand_iff (r : Request) (t : Option Track) :
    freshRuling.expected r t = .established ↔
      (r = .exclusion ∨ r = .act .established) ∧ t = some .conduct := by
  cases r with
  | exclusion => cases t with
    | none => simp [freshRuling, reviewTrack]
    | some k => cases k <;> simp [freshRuling, reviewTrack]
  | act b =>
    cases b <;> cases t with
    | none => simp [freshRuling, reviewTrack]
    | some k => cases k <;> simp [freshRuling, reviewTrack]

theorem no_remand_ground_iff (r : Request) (t : Option Track) :
    freshRuling.expected r t = .negated ↔ r = .act .negated ∨ t = some .asset := by
  cases r with
  | exclusion => cases t with
    | none => simp [freshRuling, reviewTrack]
    | some k => cases k <;> simp [freshRuling, reviewTrack]
  | act b =>
    cases b <;> cases t with
    | none => simp [freshRuling, reviewTrack]
    | some k => cases k <;> simp [freshRuling, reviewTrack]

theorem pending_remand_iff (r : Request) (t : Option Track) :
    freshRuling.expected r t = .undetermined ↔
      ¬ ((r = .exclusion ∨ r = .act .established) ∧ t = some .conduct) ∧
      ¬ (r = .act .negated ∨ t = some .asset) := by
  rw [← remand_iff, ← no_remand_ground_iff]
  cases freshRuling.expected r t <;> simp

/-- 错误实现：把任何程序不符都视为第五项发回事由。反向误用击破该实现。 -/
theorem symmetric_error_fails :
    ¬ ∀ (r : Request) (k : Track), freshRuling.expected r (some k) = .established ↔
        reviewTrack.expected r ≠ some k := by
  intro h
  have bad := (h (.act .negated) .asset).mpr (by simp [reviewTrack])
  cases bad

/-- 即使枚举全集不变，交换条号或异议对象仍会破坏这些对应关系。 -/
theorem source_bindings :
    ("第二百二十七条", [Track.asset]) ∈ trackTerms.entries ∧
    ("第二百二十五条", [Track.conduct]) ∈ trackTerms.entries ∧
    ("排除执行异议", [Request.exclusion]) ∈ requestTerms.entries ∧
    ("执行行为异议", [Request.act .established, .act .negated, .act .undetermined]) ∈ requestTerms.entries ∧
    ("同一执行行为", [RepeatKind.conduct]) ∈ repeatTerms.entries ∧
    ("同一执行标的", [RepeatKind.asset]) ∈ repeatTerms.entries ∧
    ("撤回异议或者被裁定驳回异议后", [Prior.withdrawn, .rejectedByRuling, .other, .unknown]) ∈
      priorTerms.entries :=
  ⟨.head _, .tail _ (.head _), .head _, .tail _ (.head _), .head _, .tail _ (.head _), .head _⟩

end CnLaw.Semantics.MixedObjection
