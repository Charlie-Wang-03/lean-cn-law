import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.Organization

/-!
# 《民法典》第 1009 条：人体基因、人体胚胎医学科研活动的边界

《中华人民共和国民法典》第一千零九条：
从事与人体基因、人体胚胎等有关的医学和科研活动，应当遵守法律、行政法规和国家有关规定，
不得危害人体健康，不得违背伦理道德，不得损害公共利益。

本模块把该条的四项规范要求展开为三态核验：遵守法律、行政法规和国家有关规定（义务），
以及不得危害人体健康、不得违背伦理道德、不得损害公共利益（三项禁止）。
适用范围以“从事与人体基因、人体胚胎等有关的医学和科研活动”为前提，同样按三态事实核验：
确认不属于该范围的，本条不适用，不得据本条认定违反；确认属于该范围的，按四项要求核验；
适用范围待核时返回 `none` 待核。事实未核定时返回 `none` 待核，存在任一确认违反即
`some false`，全部确认符合方为 `some true`。本模块不替代伦理审查、行政监管或侵权责任判断。
-/

namespace CnLaw.Semantics.HumanGeneticResearch

open CnLaw
open CnLaw.Organization
open CnLaw.LegalModel

/-- 一项医学或科研活动的事实状态。

`related` 为是否属于从事与人体基因、人体胚胎等有关的医学和科研活动的三态事实；
`compliesLaws` 为是否遵守法律、行政法规和国家有关规定；
`harmsHealth`、`violatesEthics`、`harmsPublicInterest` 分别为是否危害人体健康、
违背伦理道德、损害公共利益的三态事实。 -/
@[legal_model] structure ActivityFacts where
  related : FactStatus
  compliesLaws : FactStatus
  harmsHealth : FactStatus
  violatesEthics : FactStatus
  harmsPublicInterest : FactStatus
  deriving Repr, DecidableEq

/-- 三项禁止性要求的强 Kleene 析取：任一项确认违反即整体禁止被违反；
三项均确认未违反才为未违反；其余为待核。 -/
@[legal_model] def prohibitionBreached (a : ActivityFacts) : FactStatus :=
  FactStatus.or (FactStatus.or a.harmsHealth a.violatesEthics) a.harmsPublicInterest

/-- 第 1009 条合规核验。

- `some true`：确认不属于本条适用范围，或确认属于适用范围且遵守义务已确认、三项禁止均确认未违反；
- `some false`：确认属于适用范围，且遵守义务确认未履行，或三项禁止中任一项确认被违反；
- `none`：适用范围待核，或确认属于适用范围、无确认违反但存在未定事实（遵守义务未定，或三项禁止中存在未定），待核。 -/
@[legal_model] def check (a : ActivityFacts) : Option Bool :=
  match a.related with
  | .negated => some true
  | .undetermined => none
  | .established =>
      if a.compliesLaws = .negated then some false
      else
        match prohibitionBreached a with
        | .established => some false
        | .undetermined => none
        | .negated =>
            match a.compliesLaws with
            | .established => some true
            | _ => none

/-- 三项禁止的展开引理：强 Kleene 析取确认成立当且仅当任一项确认成立。 -/
theorem prohibitionBreached_established_iff (a : ActivityFacts) :
    prohibitionBreached a = .established ↔
      a.harmsHealth = .established ∨ a.violatesEthics = .established ∨
        a.harmsPublicInterest = .established := by
  unfold prohibitionBreached
  cases a.harmsHealth <;> cases a.violatesEthics <;> cases a.harmsPublicInterest <;>
    simp [FactStatus.or]

/-- 三项禁止均确认未违反时，整体禁止未被违反。 -/
theorem prohibitionBreached_negated_iff (a : ActivityFacts) :
    prohibitionBreached a = .negated ↔
      a.harmsHealth = .negated ∧ a.violatesEthics = .negated ∧
        a.harmsPublicInterest = .negated := by
  unfold prohibitionBreached
  cases a.harmsHealth <;> cases a.violatesEthics <;> cases a.harmsPublicInterest <;>
    simp [FactStatus.or]

/-- 确认不属于人体基因、人体胚胎相关医学科研活动的，本条不适用，不据本条认定违反。 -/
theorem out_of_scope_passes (a : ActivityFacts) (h : a.related = .negated) :
    check a = some true := by
  simp [check, h]

/-- 适用范围待核时，核验结果为待核（不要求先核定适用范围）。 -/
theorem scope_pending_none (a : ActivityFacts) (h : a.related = .undetermined) :
    check a = none := by
  simp [check, h]

/-- 确认属于适用范围且遵守法律、行政法规和国家有关规定确认未履行的，核验不通过。 -/
theorem noncompliance_fails (a : ActivityFacts) (h : a.related = .established)
    (hc : a.compliesLaws = .negated) :
    check a = some false := by
  simp [check, h, hc]

/-- 确认属于适用范围且任一禁止确认被违反的，核验不通过（其他事实是否未定不影响）。 -/
theorem prohibition_breach_fails (a : ActivityFacts) (h : a.related = .established)
    (hb : prohibitionBreached a = .established) :
    check a = some false := by
  by_cases hc : a.compliesLaws = .negated
  · simp [check, h, hc]
  · simp [check, h, hc, hb]

/-- 确认属于适用范围且遵守义务与三项禁止均确认符合的，核验通过。 -/
theorem compliant_passes (a : ActivityFacts) (h : a.related = .established)
    (hc : a.compliesLaws = .established)
    (hh : a.harmsHealth = .negated) (he : a.violatesEthics = .negated)
    (hp : a.harmsPublicInterest = .negated) :
    check a = some true := by
  have hb : prohibitionBreached a = .negated :=
    (prohibitionBreached_negated_iff a).mpr ⟨hh, he, hp⟩
  simp [check, h, hc, hb]

/-- 核验为 none 的刻画：适用范围待核，或确认属于适用范围，遵守义务未确认未履行，
且不存在确认违反的禁止，但遵守义务或禁止项存在未定事实。 -/
theorem check_none_iff (a : ActivityFacts) :
    check a = none ↔
      a.related = .undetermined ∨
        (a.related = .established ∧ a.compliesLaws ≠ .negated ∧
          prohibitionBreached a ≠ .established ∧
            (prohibitionBreached a = .undetermined ∨ a.compliesLaws = .undetermined)) := by
  cases hr : a.related with
  | negated => simp [check, hr]
  | undetermined => simp [check, hr]
  | established =>
      by_cases hc : a.compliesLaws = .negated
      · simp [check, hr, hc]
      · cases hb : prohibitionBreached a <;> cases hcomp : a.compliesLaws <;>
          simp [check, hr, hb, hcomp]

/-- 核验为 some false 的刻画：确认属于适用范围，且遵守义务确认未履行或任一禁止确认被违反。 -/
theorem check_eq_some_false_iff (a : ActivityFacts) :
    check a = some false ↔
      a.related = .established ∧
        (a.compliesLaws = .negated ∨ prohibitionBreached a = .established) := by
  cases hr : a.related with
  | negated => simp [check, hr]
  | undetermined => simp [check, hr]
  | established =>
      by_cases hc : a.compliesLaws = .negated
      · simp [check, hr, hc]
      · cases hb : prohibitionBreached a <;> cases hcomp : a.compliesLaws <;>
          simp [check, hr, hb, hcomp]

/-- 核验为 some true 的刻画：确认不属适用范围，或确认属于适用范围且遵守义务与三项禁止均确认符合。 -/
theorem check_eq_some_true_iff (a : ActivityFacts) :
    check a = some true ↔
      a.related = .negated ∨
        (a.related = .established ∧ a.compliesLaws = .established ∧
          prohibitionBreached a = .negated) := by
  cases hr : a.related with
  | negated => simp [check, hr]
  | undetermined => simp [check, hr]
  | established =>
      by_cases hc : a.compliesLaws = .negated
      · simp [check, hr, hc]
      · cases hb : prohibitionBreached a <;> cases hcomp : a.compliesLaws <;>
          simp [check, hr, hb, hcomp]

/-- 边界回归：合规、违反任一禁止、未履行遵守义务、事实未定、不属适用范围、适用范围待核。 -/
theorem boundary_examples :
    let ok : ActivityFacts :=
      ⟨.established, .established, .negated, .negated, .negated⟩
    let harm : ActivityFacts :=
      ⟨.established, .established, .established, .negated, .negated⟩
    let ethics : ActivityFacts :=
      ⟨.established, .established, .negated, .established, .negated⟩
    let publicInterest : ActivityFacts :=
      ⟨.established, .established, .negated, .negated, .established⟩
    let noncompliant : ActivityFacts :=
      ⟨.established, .negated, .negated, .negated, .negated⟩
    let pending : ActivityFacts :=
      ⟨.established, .established, .negated, .undetermined, .negated⟩
    let unrelated : ActivityFacts :=
      ⟨.negated, .negated, .established, .established, .established⟩
    let scopePending : ActivityFacts :=
      ⟨.undetermined, .established, .negated, .negated, .negated⟩
    check ok = some true ∧ check harm = some false ∧ check ethics = some false ∧
      check publicInterest = some false ∧ check noncompliant = some false ∧
      check pending = none ∧ check unrelated = some true ∧ check scopePending = none := by
  decide

/-- 多项禁止同时被违反仍为一次否定，不叠加计算；任一项确立违反即足以否定。 -/
theorem multiple_violations_still_single_fail :
    let a : ActivityFacts := ⟨.established, .undetermined, .established, .established, .established⟩
    check a = some false ∧
      prohibitionBreached a = .established := by
  decide

/-- 旧的二值适用范围版本（`related : Bool`）的核验，仅作 162 格回归对照。 -/
@[legal_auxiliary "旧二值适用范围版本，仅作 162 格回归对照"]
def checkBoolScope (related : Bool) (compliesLaws harmsHealth violatesEthics
    harmsPublicInterest : FactStatus) : Option Bool :=
  if related = false then some true
  else if compliesLaws = .negated then some false
  else
    match FactStatus.or (FactStatus.or harmsHealth violatesEthics) harmsPublicInterest with
    | .established => some false
    | .undetermined => none
    | .negated =>
        match compliesLaws with
        | .established => some true
        | _ => none

/-- 162 格回归：适用范围已确认（属于或不属于）时，三态范围核验与原二值版本逐格一致；
适用范围待核的 81 格一律返回 `none`。 -/
theorem check_agrees_with_bool_scope_162 :
    (∀ (r : Bool) (c hh he hp : FactStatus),
        check ⟨(if r then .established else .negated), c, hh, he, hp⟩ =
          checkBoolScope r c hh he hp) ∧
      (∀ (c hh he hp : FactStatus),
        check ⟨.undetermined, c, hh, he, hp⟩ = none) := by
  constructor
  · intro r c hh he hp
    cases r <;> cases c <;> cases hh <;> cases he <;> cases hp <;> rfl
  · intro c hh he hp
    rfl

/-! ## 法源绑定与第 1009 条逐项 NormVerify 投影 -/

section LegalBinding

open CnLaw.LawSource

@[legal_source] def civil1009 : SourceText :=
  ⟨⟨.registered "cn_03_001", "2020-05-28", .ordinary 1009, "1"⟩,
   "从事与人体基因、人体胚胎等有关的医学和科研活动，应当遵守法律、行政法规和国家有关规定，不得危害人体健康，不得违背伦理道德，不得损害公共利益。"⟩

@[legal_model] def humanGeneticResearchBinding :
    LegalModel ((ActivityFacts → Option Bool) × (ActivityFacts → FactStatus)) :=
  LegalModel.literal civil1009
    "第1009条要求从事与人体基因、人体胚胎等有关的医学和科研活动遵守法律、行政法规和国家有关规定，并禁止危害人体健康、违背伦理道德、损害公共利益。"
    "适用范围限于与人体基因、人体胚胎等有关的医学和科研活动；四项要求全部采用三态核验。属于适用范围且有确认违反即不通过；不属适用范围时本条不适用；事实未定时待核。伦理审查、行政监管与侵权责任另属外部判断。"
    (check, prohibitionBreached)
    (methods := [.literal])
    (externalFacts := ["活动是否与人体基因、人体胚胎等有关的医学或科研活动；是否遵守法律、行政法规和国家有关规定；是否危害人体健康、违背伦理道德、损害公共利益。"])

/-- 《民法典》第 1009 条四项规范要素。 -/
@[legal_model, legal_non_action]
inductive Art1009NormClause where
  | complyLawsAndRegulations
  | noHarmHumanHealth
  | noViolateEthicsMorality
  | noHarmPublicInterest
  deriving DecidableEq, Repr

/-- 全条文本映射模型：覆盖第 1009 条全部实词。 -/
@[legal_model] def art1009FullTextModel : LegalModel (List Art1009NormClause) :=
  LegalModel.literal civil1009
    "第1009条完整文本四项规范要素：遵守法律法规与国家规定、不得危害人体健康、不得违背伦理道德、不得损害公共利益。"
    "全条文本映射模型，不承担单一结构化记录投影。"
    [.complyLawsAndRegulations, .noHarmHumanHealth, .noViolateEthicsMorality, .noHarmPublicInterest]

@[legal_model] def art1009FullTextMapping : EnumerationMapping art1009FullTextModel :=
  art1009FullTextModel.mapAtoms
    [("从事与人体基因、人体胚胎等有关的医学和科研活动，应当遵守法律、行政法规和国家有关规定",
       .complyLawsAndRegulations),
     ("不得危害人体健康", .noHarmHumanHealth),
     ("不得违背伦理道德", .noViolateEthicsMorality),
     ("不得损害公共利益", .noHarmPublicInterest)]

/-- 四项结构化记录投影：义务项。 -/
@[legal_model] def art1009DutyModel : LegalModel (List Art1009NormClause) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_001", "2020-05-28", .ordinary 1009, "1"⟩,
      "从事与人体基因、人体胚胎等有关的医学和科研活动，应当遵守法律、行政法规和国家有关规定"⟩)
    "第1009条义务：从事相关活动应当遵守法律、行政法规和国家有关规定。"
    "全国库第1009条义务记录投影。"
    [.complyLawsAndRegulations]

@[legal_model] def art1009DutyMapping : EnumerationMapping art1009DutyModel :=
  art1009DutyModel.mapAtoms
    [("从事与人体基因、人体胚胎等有关的医学和科研活动，应当遵守法律、行政法规和国家有关规定",
      .complyLawsAndRegulations)]

@[norm_projection] def art1009DutyProjection : EnumerationProjection art1009DutyModel :=
  art1009DutyMapping.statement .duty
    "从事与人体基因、人体胚胎等有关的医学和科研活动的组织或个人"
    (prerequisites := ["从事与人体基因、人体胚胎等有关的医学和科研活动"])
    (decode := fun text => do
      guard (text == "遵守法律、行政法规和国家有关规定")
      some [.complyLawsAndRegulations])

/-- 三项禁止记录投影。 -/
@[legal_auxiliary "投影主体字符串常量，纯文本辅助"]
def art1009Actor : String :=
  "从事与人体基因、人体胚胎等有关的医学和科研活动的组织或个人"

@[legal_auxiliary "投影前提条件字符串常量，纯文本辅助"]
def art1009ScopeCond : String := "从事与人体基因、人体胚胎等有关的医学和科研活动"

@[legal_model] def art1009NoHarmModel : LegalModel (List Art1009NormClause) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_001", "2020-05-28", .ordinary 1009, "1"⟩, "不得危害人体健康"⟩)
    "第1009条禁止：不得危害人体健康。"
    "全国库第1009条禁止记录投影。"
    [.noHarmHumanHealth]

@[legal_model] def art1009NoHarmMapping : EnumerationMapping art1009NoHarmModel :=
  art1009NoHarmModel.mapAtoms [("不得危害人体健康", .noHarmHumanHealth)]

@[norm_projection] def art1009NoHarmProjection : EnumerationProjection art1009NoHarmModel :=
  art1009NoHarmMapping.statement .prohibition art1009Actor
    (prerequisites := [art1009ScopeCond])
    (decode := fun text => do
      guard (text == "不得危害人体健康")
      some [.noHarmHumanHealth])

@[legal_model] def art1009NoViolateEthicsModel : LegalModel (List Art1009NormClause) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_001", "2020-05-28", .ordinary 1009, "1"⟩, "不得违背伦理道德"⟩)
    "第1009条禁止：不得违背伦理道德。"
    "全国库第1009条禁止记录投影。"
    [.noViolateEthicsMorality]

@[legal_model] def art1009NoViolateEthicsMapping : EnumerationMapping art1009NoViolateEthicsModel :=
  art1009NoViolateEthicsModel.mapAtoms [("不得违背伦理道德", .noViolateEthicsMorality)]

@[norm_projection] def art1009NoViolateEthicsProjection :
    EnumerationProjection art1009NoViolateEthicsModel :=
  art1009NoViolateEthicsMapping.statement .prohibition art1009Actor
    (prerequisites := [art1009ScopeCond])
    (decode := fun text => do
      guard (text == "不得违背伦理道德")
      some [.noViolateEthicsMorality])

@[legal_model] def art1009NoHarmPublicModel : LegalModel (List Art1009NormClause) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_001", "2020-05-28", .ordinary 1009, "1"⟩, "不得损害公共利益"⟩)
    "第1009条禁止：不得损害公共利益。"
    "全国库第1009条禁止记录投影。"
    [.noHarmPublicInterest]

@[legal_model] def art1009NoHarmPublicMapping : EnumerationMapping art1009NoHarmPublicModel :=
  art1009NoHarmPublicModel.mapAtoms [("不得损害公共利益", .noHarmPublicInterest)]

@[norm_projection] def art1009NoHarmPublicProjection :
    EnumerationProjection art1009NoHarmPublicModel :=
  art1009NoHarmPublicMapping.statement .prohibition art1009Actor
    (prerequisites := [art1009ScopeCond])
    (decode := fun text => do
      guard (text == "不得损害公共利益")
      some [.noHarmPublicInterest])

end LegalBinding

end CnLaw.Semantics.HumanGeneticResearch
