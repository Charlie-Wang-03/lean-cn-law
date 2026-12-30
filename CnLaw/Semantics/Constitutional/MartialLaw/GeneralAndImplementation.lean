import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans

/-!
# 《中华人民共和国戒严法》总则与戒严实施补全（第1、2、4—7、9—11条）

1996年3月1日通过、公布并施行（全国目录 `cn_02_028`，版别 `1996-03-01`）。
全部引文逐字核对自仓内固定全文 `corpus/national/cn_02_028/articles/`（来源镜像 `lexifina/china-law@8cfb75cf/法律/戒严法`）。

本模块与既有 `Lifting.lean`（第3、12、17条）、`Measures.lean`（第8、13—16、21、23、26、28条）
及 `EnforcementAndSupplementary.lean`（第18—20、22、24—25、27、29—32条）分工衔接，
覆盖第一章总则（第1、2、4—7条）与第二章戒严的实施（第9—11条）全部剩余条文：
- 第1条：根据中华人民共和国宪法制定本法；
- 第2条：发生严重危及国家统一、安全或社会公共安全的动乱、暴乱或严重骚乱，不采取非常措施不足以维护社会秩序、保护人民生命和财产安全的紧急状态时，国家可以决定实行戒严；
- 第4条：戒严期间为保证戒严实施和维护社会治安秩序，国家可依法在戒严地区内对公民权利和自由的行使作出特别规定；
- 第5条：戒严地区内人民政府的恢复秩序与民生保障职责；
- 第6条：戒严地区内一切组织和个人的遵守戒严令及协助职责；
- 第7条：国家对守法组织和个人合法权益的保护职责；
- 第9条：戒严组织实施机关分级分工与戒严实施机关法定定义；
- 第10条：戒严指挥机构建立、统一部署协调以及人民解放军军事指挥体制；
- 第11条：戒严令应当规定的地域范围、起始时间、实施机关等事项。

所有判断均采用三值 `FactStatus` 严格核验；事实未核定保留 `.undetermined`，不以缺证冒充成立或否定。
-/

namespace CnLaw.Semantics.Constitutional.MartialLaw.GeneralAndImplementation
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的逻辑等价引理。"]
private theorem gi_or_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值合取否定的逻辑等价引理。"]
private theorem gi_and_negated (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值析取否定的逻辑等价引理。"]
private theorem gi_or_negated (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

/-! ## 第1条：宪法依据 -/

/-- 第1条明示立法依据为中华人民共和国宪法。 -/
@[legal_model, legal_non_action] inductive ConstitutionalBasis where
  | prcConstitution
  deriving DecidableEq, Repr

@[legal_model] def art1BasisGrounded (basis : ConstitutionalBasis) (enactedUnderBasis : FactStatus) :
    FactStatus :=
  match basis with
  | .prcConstitution => enactedUnderBasis

@[legal_model] def art1BasisBinding : LegalModel (ConstitutionalBasis → FactStatus → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 1) "1"
      "根据中华人民共和国宪法，制定本法。")
    "本法以中华人民共和国宪法为直接立法依据。"
    "仅刻画第1条立法依据指向，不替代各条具体合宪性审查。"
    art1BasisGrounded
    (externalFacts := ["待核文本是否依据中华人民共和国宪法制定。"])

theorem art1BasisGrounded_iff (b : ConstitutionalBasis) (e : FactStatus) :
    art1BasisGrounded b e = .established ↔ e = .established := by
  cases b
  rfl

/-! ## 第2条：实行戒严的紧急状态实体要件 -/

/-- 第2条明列的三类严重社会事件。 -/
@[legal_model, legal_non_action] inductive SevereEventKind where
  | turmoil
  | riot
  | seriousDisturbance
  deriving DecidableEq, Repr

/-- 第2条明列的三类严重危及的法益对象。 -/
@[legal_model, legal_non_action] inductive EndangeredInterest where
  | nationalUnity
  | nationalSecurity
  | publicSafety
  deriving DecidableEq, Repr

/-- 第2条实行戒严的实质要件事实。 -/
@[legal_model] structure Art2EmergencyFacts where
  eventOccurs : SevereEventKind → FactStatus
  interestEndangered : EndangeredInterest → FactStatus
  extraordinaryNeededForOrder : FactStatus
  extraordinaryNeededForLifeProperty : FactStatus
  inEmergencyState : FactStatus

/-- 发生严重危及国家统一、安全或社会公共安全任一法益的动乱、暴乱或严重骚乱，且不采取非常措施不足以维护社会秩序与保护人民生命财产安全的紧急状态时，国家可以决定实行戒严。 -/
@[legal_model] def martialLawDecisionAllowed (f : Art2EmergencyFacts) : FactStatus :=
  let eventOk :=
    (f.eventOccurs .turmoil).or ((f.eventOccurs .riot).or (f.eventOccurs .seriousDisturbance))
  let interestOk :=
    (f.interestEndangered .nationalUnity).or
      ((f.interestEndangered .nationalSecurity).or (f.interestEndangered .publicSafety))
  FactStatus.all
    [eventOk, interestOk, f.extraordinaryNeededForOrder, f.extraordinaryNeededForLifeProperty,
      f.inEmergencyState]

@[legal_model] def art2Binding : LegalModel (Art2EmergencyFacts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 2) "1"
      "在发生严重危及国家的统一、安全或者社会公共安全的动乱、暴乱或者严重骚乱，不采取非常措施不足以维护社会秩序、保护人民的生命和财产安全的紧急状态时，国家可以决定实行戒严。")
    "实行戒严须同时满足三类事件之一、严重危及三类法益之一、不采取非常措施不足以维护社会秩序及保护人民生命财产安全并构成紧急状态。"
    "仅刻画第2条授权决定实行戒严的实体门槛，不替代第3条程序要件，亦不推定国家必须实行戒严。"
    martialLawDecisionAllowed
    (externalFacts := ["事件类型认定、法益危及程度、常规措施是否足以维持秩序及保护生命财产安全、紧急状态认定。"])

theorem martialLawDecisionAllowed_iff (f : Art2EmergencyFacts) :
    martialLawDecisionAllowed f = .established ↔
      (f.eventOccurs .turmoil = .established ∨ f.eventOccurs .riot = .established ∨
        f.eventOccurs .seriousDisturbance = .established) ∧
      (f.interestEndangered .nationalUnity = .established ∨
        f.interestEndangered .nationalSecurity = .established ∨
        f.interestEndangered .publicSafety = .established) ∧
      f.extraordinaryNeededForOrder = .established ∧
      f.extraordinaryNeededForLifeProperty = .established ∧
      f.inEmergencyState = .established := by
  simp only [martialLawDecisionAllowed, FactStatus.all, FactStatus.and_eq_established_iff,
    gi_or_established, and_true]

theorem martialLawDecisionAllowed_negated_iff (f : Art2EmergencyFacts) :
    martialLawDecisionAllowed f = .negated ↔
      (f.eventOccurs .turmoil = .negated ∧ f.eventOccurs .riot = .negated ∧
        f.eventOccurs .seriousDisturbance = .negated) ∨
      (f.interestEndangered .nationalUnity = .negated ∧
        f.interestEndangered .nationalSecurity = .negated ∧
        f.interestEndangered .publicSafety = .negated) ∨
      f.extraordinaryNeededForOrder = .negated ∨
      f.extraordinaryNeededForLifeProperty = .negated ∨
      f.inEmergencyState = .negated := by
  simp only [martialLawDecisionAllowed, FactStatus.all, gi_and_negated, gi_or_negated]
  grind only

/-! ## 第4条：戒严期间对公民权利和自由行使的特别规定 -/

@[legal_model] structure Art4SpecialProvisionFacts where
  duringMartialLaw : FactStatus
  forEnsuringImplementation : FactStatus
  forMaintainingPublicOrder : FactStatus
  inAccordanceWithThisLaw : FactStatus
  withinMartialArea : FactStatus

@[legal_model] def specialRightsRuleAllowed (f : Art4SpecialProvisionFacts) : FactStatus :=
  FactStatus.all
    [f.duringMartialLaw, f.forEnsuringImplementation, f.forMaintainingPublicOrder,
      f.inAccordanceWithThisLaw, f.withinMartialArea]

@[legal_model] def art4Binding : LegalModel (Art4SpecialProvisionFacts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 4) "1"
      "戒严期间，为保证戒严的实施和维护社会治安秩序，国家可以依照本法在戒严地区内，对宪法、法律规定的公民权利和自由的行使作出特别规定。")
    "国家对公民宪法和法律权利自由行使作出特别规定，须限于戒严期间、戒严地区内，为保证戒严实施和维护社会治安秩序，且须依照本法。"
    "仅核对第4条授权前提，不涵盖具体措施种类，亦不豁免本法明确限制。"
    specialRightsRuleAllowed
    (externalFacts := ["是否处于戒严期间、目的要件、是否依照本法以及是否限于戒严地区内。"])

theorem specialRightsRuleAllowed_iff (f : Art4SpecialProvisionFacts) :
    specialRightsRuleAllowed f = .established ↔
      f.duringMartialLaw = .established ∧ f.forEnsuringImplementation = .established ∧
      f.forMaintainingPublicOrder = .established ∧ f.inAccordanceWithThisLaw = .established ∧
      f.withinMartialArea = .established := by
  simp [specialRightsRuleAllowed, FactStatus.all_eq_established_iff]

/-! ## 第5条：戒严地区内人民政府的恢复秩序与保障义务 -/

/-- 第5条明列人民政府保障的三项核心目标。 -/
@[legal_model, legal_non_action] inductive GovProtectionGoal where
  | restoreNormalOrder
  | protectLifeAndProperty
  | ensureBasicNecessities
  deriving DecidableEq, Repr

@[legal_model] def govProtectionDutyDue (inMartialArea isPeoplesGov : FactStatus)
    (_goal : GovProtectionGoal) : FactStatus :=
  inMartialArea.and isPeoplesGov

@[legal_model] def art5Binding : LegalModel (FactStatus → FactStatus → GovProtectionGoal → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 5) "1"
      "戒严地区内的人民政府应当依照本法采取必要的措施，尽快恢复正常社会秩序，保障人民的生命和财产安全以及基本生活必需品的供应。")
    "戒严地区内的人民政府负有依照本法采取必要措施、尽快恢复正常社会秩序、保障人民生命财产安全及基本生活必需品供应的法定义务。"
    "仅判断义务主体与地域范围触发，不量化“尽快”或替代具体措施合法性审查。"
    govProtectionDutyDue
    (externalFacts := ["行政区划是否位于戒严地区内及主体是否为人民政府。"])

theorem govProtectionDutyDue_iff (a g : FactStatus) (goal : GovProtectionGoal) :
    govProtectionDutyDue a g goal = .established ↔ a = .established ∧ g = .established :=
  FactStatus.and_eq_established_iff a g

/-! ## 第6条：戒严地区内一切组织和个人的遵守与协助义务 -/

/-- 第6条明列的两类义务主体。 -/
@[legal_model, legal_non_action] inductive MartialAreaSubject where
  | organization
  | individual
  deriving DecidableEq, Repr

@[legal_model] def subjectComplianceAssistDue (inMartialArea : FactStatus)
    (_subject : MartialAreaSubject) : FactStatus :=
  inMartialArea

@[legal_model] def art6Binding : LegalModel (FactStatus → MartialAreaSubject → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 6) "1"
      "戒严地区内的一切组织和个人，必须严格遵守戒严令和实施戒严令的规定，积极协助人民政府恢复正常社会秩序。")
    "位于戒严地区内的一切组织和个人均负有严格遵守戒严令及实施规定并积极协助人民政府恢复正常社会秩序的义务。"
    "仅判断戒严地区内组织与个人义务的触发，不替代个案违法责任认定。"
    subjectComplianceAssistDue
    (externalFacts := ["组织或个人是否处于戒严地区内。"])

theorem subjectComplianceAssistDue_iff (a : FactStatus) (s : MartialAreaSubject) :
    subjectComplianceAssistDue a s = .established ↔ a = .established :=
  Iff.rfl

/-! ## 第7条：国家对守法组织和个人合法权益的保护义务 -/

@[legal_model] def lawfulRightsProtectionDue (compliesWithMartialOrder compliesWithImplRules : FactStatus) :
    FactStatus :=
  compliesWithMartialOrder.and compliesWithImplRules

@[legal_model] def art7Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 7) "1"
      "国家对遵守戒严令和实施戒严令的规定的组织和个人，采取有效措施保护其合法权益不受侵犯。")
    "组织和个人遵守戒严令及实施戒严令的规定时，国家负有采取有效措施保护其合法权益不受侵犯的义务。"
    "仅刻画第7条保护义务的法定前提，不反向推出未遵守者可被任意侵犯合法权益。"
    lawfulRightsProtectionDue
    (externalFacts := ["组织或个人是否遵守戒严令及实施戒严令的规定。"])

theorem lawfulRightsProtectionDue_iff (o r : FactStatus) :
    lawfulRightsProtectionDue o r = .established ↔ o = .established ∧ r = .established :=
  FactStatus.and_eq_established_iff o r

/-! ## 第9条：戒严实施机关的分级分工与定义 -/

/-- 第9条区分全国或个别省级全域戒严与省内部分地区戒严两类地域层级。 -/
@[legal_model, legal_non_action] inductive ImplementationScope where
  | nationwideOrWholeProvincial
  | partOfProvincial
  deriving DecidableEq, Repr

/-- 第9条明列的组织实施机关。 -/
@[legal_model, legal_non_action] inductive ImplementingOrgan where
  | stateCouncil
  | provincialGovernment
  deriving DecidableEq, Repr

/-- 判定候选机关是否属于第9条规定的戒严组织实施机关（第3款称为戒严实施机关）：
全国或个别省级全域由国务院组织实施；省内部分地区由省级人民政府组织实施，必要时国务院可以直接组织实施。 -/
@[legal_model] def isMartialImplementingOrgan (scope : ImplementationScope)
    (organ : ImplementingOrgan) (necessaryForDirect : FactStatus) : FactStatus :=
  match scope, organ with
  | .nationwideOrWholeProvincial, .stateCouncil => .established
  | .nationwideOrWholeProvincial, .provincialGovernment => .negated
  | .partOfProvincial, .provincialGovernment => .established
  | .partOfProvincial, .stateCouncil => necessaryForDirect

@[legal_model] def art9Binding :
    LegalModel (ImplementationScope → ImplementingOrgan → FactStatus → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 9) "1"
      "全国或者个别省、自治区、直辖市的戒严，由国务院组织实施。")
    "全国或个别省级全域戒严由国务院组织实施；省内部分地区戒严原则上由省级人民政府组织实施，必要时国务院可以直接组织实施；组织实施戒严的机关称为戒严实施机关。"
    "仅按第9条三款核定组织实施机关资格，不判断第3条戒严决定程序是否成立。"
    isMartialImplementingOrgan
    (methods := [.literal, .systematic])
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 9) "2"
          "省、自治区、直辖市的范围内部分地区的戒严，由省、自治区、直辖市人民政府组织实施；必要时，国务院可以直接组织实施。")
        "第9条第2款规定省内部分地区戒严的组织实施与国务院必要时直接组织实施。",
       .related (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 9) "3"
          "组织实施戒严的机关称为戒严实施机关。")
        "第9条第3款给出戒严实施机关的法定定义。"])
    (externalFacts := ["戒严地域范围及省内部分地区是否具备国务院直接组织实施的必要性。"])

theorem isMartialImplementingOrgan_cases (n : FactStatus) :
    isMartialImplementingOrgan .nationwideOrWholeProvincial .stateCouncil n = .established ∧
    isMartialImplementingOrgan .nationwideOrWholeProvincial .provincialGovernment n = .negated ∧
    isMartialImplementingOrgan .partOfProvincial .provincialGovernment n = .established ∧
    isMartialImplementingOrgan .partOfProvincial .stateCouncil n = n := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 第10条：戒严指挥机构与人民解放军指挥体制 -/

@[legal_model] structure Art10CommandFacts where
  isImplementingOrgan : FactStatus
  commandBodyEstablished : FactStatus
  underUnifiedDeployment : FactStatus
  designatedByCmc : FactStatus
  plaPerformingMartialDuty : FactStatus

/-- 第10条第1款：戒严实施机关建立戒严指挥机构，由戒严指挥机构协调行动并统一部署实施戒严措施。 -/
@[legal_model] def commandBodyAuthorityActive (f : Art10CommandFacts) : FactStatus :=
  f.isImplementingOrgan.and f.commandBodyEstablished

/-- 第10条第2款：执行戒严任务的人民解放军，在戒严指挥机构统一部署下，由中央军事委员会指定的军事机关实施指挥。 -/
@[legal_model] def plaMilitaryCommandValid (f : Art10CommandFacts) : FactStatus :=
  FactStatus.all [f.plaPerformingMartialDuty, f.underUnifiedDeployment, f.designatedByCmc]

@[legal_model] def art10Binding :=
  LegalModel.mk
    { source := LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 10) "1"
        "戒严实施机关建立戒严指挥机构，由戒严指挥机构协调执行戒严任务的有关方面的行动，统一部署和实施戒严措施。"
      methods := [.literal, .systematic]
      supporting :=
        [.related (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 10) "2"
            "执行戒严任务的人民解放军，在戒严指挥机构的统一部署下，由中央军事委员会指定的军事机关实施指挥。")
          "第10条第2款规定执行戒严任务的人民解放军在统一部署下由中央军委指定军事机关指挥。"]
      conclusion := "戒严指挥机构由戒严实施机关建立并负责协调与统一部署实施戒严措施；执行戒严任务的人民解放军须在统一部署下由中央军委指定的军事机关实施指挥。"
      externalFacts := ["实施机关资格、指挥机构设立事实、统一部署前提及中央军委指定军事机关事实。"]
      scopeNote := "仅核对第10条两款指挥体制要件，不替代第8条派出决定程序。" }
    (commandBodyAuthorityActive, plaMilitaryCommandValid)

theorem commandBodyAuthorityActive_iff (f : Art10CommandFacts) :
    commandBodyAuthorityActive f = .established ↔
      f.isImplementingOrgan = .established ∧ f.commandBodyEstablished = .established :=
  FactStatus.and_eq_established_iff f.isImplementingOrgan f.commandBodyEstablished

theorem plaMilitaryCommandValid_iff (f : Art10CommandFacts) :
    plaMilitaryCommandValid f = .established ↔
      f.plaPerformingMartialDuty = .established ∧
      f.underUnifiedDeployment = .established ∧
      f.designatedByCmc = .established := by
  simp [plaMilitaryCommandValid, FactStatus.all_eq_established_iff]

/-! ## 第11条：戒严令应当规定的事项 -/

/-- 第11条明列戒严令应当规定的三项必备事项及开放项“等事项”。 -/
@[legal_model, legal_non_action] inductive MartialOrderItem where
  | territorialScope
  | startTime
  | implementingOrgan
  | otherMatters
  deriving DecidableEq, Repr

/-- 核对戒严令是否载明第11条明列的三项核心事项（地域范围、起始时间、实施机关）；开放项“等事项”不阻断最低法定记载核验。 -/
@[legal_model] def martialOrderContainsRequired (hasItem : MartialOrderItem → FactStatus) :
    FactStatus :=
  FactStatus.all
    [hasItem .territorialScope, hasItem .startTime, hasItem .implementingOrgan]

@[legal_model] def art11Binding : LegalModel ((MartialOrderItem → FactStatus) → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 11) "1"
      "戒严令应当规定戒严的地域范围、起始时间、实施机关等事项。")
    "戒严令至少应当明确规定戒严的地域范围、起始时间与实施机关三项明列事项。"
    "仅核对第11条明列必备记载项，不推定“等事项”的具体外延。"
    martialOrderContainsRequired
    (externalFacts := ["戒严令文本是否载明地域范围、起始时间及实施机关。"])

theorem martialOrderContainsRequired_iff (h : MartialOrderItem → FactStatus) :
    martialOrderContainsRequired h = .established ↔
      h .territorialScope = .established ∧ h .startTime = .established ∧
      h .implementingOrgan = .established := by
  simp [martialOrderContainsRequired, FactStatus.all_eq_established_iff]

/-! ## 逐条机器核验映射与投影（第1、2、4—7、9—11条） -/

@[legal_model] def art1BasisScope : LegalModel (List ConstitutionalBasis) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 1) "1"
      "根据中华人民共和国宪法，制定本法。")
    "第1条明示立法依据为中华人民共和国宪法。"
    "仅核对第1条原文与结构化记录。"
    [.prcConstitution]

@[legal_model] def art1BasisMapping : LegalModel.EnumerationMapping art1BasisScope :=
  art1BasisScope.mapSingleExplicit "根据中华人民共和国宪法，制定本法" [.prcConstitution]

@[norm_projection] def art1Projection : LegalModel.EnumerationProjection art1BasisScope :=
  art1BasisMapping.statement .purpose "国家"
    (decode := art1BasisMapping.decodeExact
      "根据宪法制定本法"
      "根据中华人民共和国宪法，制定本法")

@[legal_model] def art2EventsScope : LegalModel (List SevereEventKind) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 2) "1"
      "在发生严重危及国家的统一、安全或者社会公共安全的动乱、暴乱或者严重骚乱，不采取非常措施不足以维护社会秩序、保护人民的生命和财产安全的紧急状态时，国家可以决定实行戒严。")
    "第2条明列动乱、暴乱、严重骚乱三类严重社会事件。"
    "仅核对第2条事件类别明列范围。"
    [.turmoil, .riot, .seriousDisturbance]

@[legal_model] def art2EventsMapping : LegalModel.EnumerationMapping art2EventsScope :=
  art2EventsScope.mapAtoms [
    ("动乱", .turmoil),
    ("暴乱", .riot),
    ("严重骚乱", .seriousDisturbance)]

@[legal_model] def art2InterestsScope : LegalModel (List EndangeredInterest) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 2) "1"
      "严重危及国家的统一、安全或者社会公共安全")
    "第2条明列国家的统一、安全和社会公共安全三类法益。"
    "仅核对第2条受危及法益明列范围。"
    [.nationalUnity, .nationalSecurity, .publicSafety]

@[legal_model] def art2InterestsMapping : LegalModel.EnumerationMapping art2InterestsScope :=
  art2InterestsScope.mapAtoms [
    ("国家的统一", .nationalUnity),
    ("安全", .nationalSecurity),
    ("社会公共安全", .publicSafety)]

@[legal_model] def art5GoalsScope : LegalModel (List GovProtectionGoal) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 5) "1"
      "戒严地区内的人民政府应当依照本法采取必要的措施，尽快恢复正常社会秩序，保障人民的生命和财产安全以及基本生活必需品的供应。")
    "第5条明列人民政府恢复正常社会秩序、保障人民生命财产安全及基本生活必需品供应三项职责目标。"
    "仅核对第5条职责目标列举。"
    [.restoreNormalOrder, .protectLifeAndProperty, .ensureBasicNecessities]

@[legal_model] def art5GoalsMapping : LegalModel.EnumerationMapping art5GoalsScope :=
  art5GoalsScope.mapAtoms [
    ("尽快恢复正常社会秩序", .restoreNormalOrder),
    ("保障人民的生命和财产安全", .protectLifeAndProperty),
    ("基本生活必需品的供应", .ensureBasicNecessities)]

@[legal_model] def art6SubjectsScope : LegalModel (List MartialAreaSubject) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 6) "1"
      "戒严地区内的一切组织和个人，必须严格遵守戒严令和实施戒严令的规定，积极协助人民政府恢复正常社会秩序。")
    "第6条明列戒严地区内的一切组织和个人两类主体。"
    "仅核对第6条主体类别列举。"
    [.organization, .individual]

@[legal_model] def art6SubjectsMapping : LegalModel.EnumerationMapping art6SubjectsScope :=
  art6SubjectsScope.mapAtoms [
    ("组织", .organization),
    ("个人", .individual)]

@[legal_model] def art9ScopeEnumModel : LegalModel (List ImplementationScope) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 9) "1"
      "全国或者个别省、自治区、直辖市的戒严，由国务院组织实施。")
    "第9条第1、2款区分全国或个别省级全域与省内部分地区两类实施地域。"
    "仅核对第9条地域层级列举。"
    [.nationwideOrWholeProvincial, .partOfProvincial]
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 9) "2"
          "省、自治区、直辖市的范围内部分地区的戒严，由省、自治区、直辖市人民政府组织实施；必要时，国务院可以直接组织实施。")
        "第9条第2款明列省内部分地区。"])

@[legal_model] def art9ScopeEnumMapping : LegalModel.EnumerationMapping art9ScopeEnumModel :=
  art9ScopeEnumModel.mapAtoms [
    ("全国或者个别省、自治区、直辖市的戒严", .nationwideOrWholeProvincial),
    ("省、自治区、直辖市的范围内部分地区的戒严", .partOfProvincial)]

@[legal_model] def art9OrganEnumModel : LegalModel (List ImplementingOrgan) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 9) "1"
      "全国或者个别省、自治区、直辖市的戒严，由国务院组织实施。")
    "第9条第1、2款明列国务院与省、自治区、直辖市人民政府两类组织实施机关。"
    "仅核对第9条实施机关列举。"
    [.stateCouncil, .provincialGovernment]
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 9) "2"
          "省、自治区、直辖市的范围内部分地区的戒严，由省、自治区、直辖市人民政府组织实施；必要时，国务院可以直接组织实施。")
        "第9条第2款明列省、自治区、直辖市人民政府。"])

@[legal_model] def art9OrganEnumMapping : LegalModel.EnumerationMapping art9OrganEnumModel :=
  art9OrganEnumModel.mapAtoms [
    ("国务院", .stateCouncil),
    ("省、自治区、直辖市人民政府", .provincialGovernment)]

@[legal_model, legal_organization_use] def art9OrganRefs :
    OrganizationReferences art9OrganEnumMapping :=
  ⟨fun
    | .stateCouncil => some (.organization CnLaw.Semantics.OrganizationAuthority.stateCouncilOrgId)
    | .provincialGovernment => none⟩

@[legal_model] def art11ItemsScope : LegalModel (List MartialOrderItem) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 11) "1"
      "戒严令应当规定戒严的地域范围、起始时间、实施机关等事项。")
    "第11条明列戒严令应当规定的地域范围、起始时间、实施机关及开放项“等事项”。"
    "仅核对第11条明列事项。"
    [.territorialScope, .startTime, .implementingOrgan, .otherMatters]

@[legal_model] def art11ItemsMapping : LegalModel.EnumerationMapping art11ItemsScope :=
  art11ItemsScope.mapAtoms [
    ("地域范围", .territorialScope),
    ("起始时间", .startTime),
    ("实施机关", .implementingOrgan),
    ("等事项", .otherMatters)]

@[legal_model, legal_non_action] inductive GeneralImplNormClause where
  | art2EmergencyPremise
  | art2DecisionPower
  | art4SpecialProvision
  | art5GovDuty
  | art6SubjectDuty
  | art7StateProtection
  | art9p1StateCouncilImpl
  | art9p2ProvincialImpl
  | art9p2StateCouncilDirect
  | art9p3ImplementingOrganDef
  | art10p1BuildCommand
  | art10p1CommandDeploy
  | art10p2PlaCommand
  | art11OrderContents
  deriving DecidableEq, Repr

-- 第2条上游全国库 `quote` 仅保留末句“国家可以决定实行戒严。”（遗漏前段67字紧急状态条件原文），
-- 对前段作逐字无投影映射，对末句按上游精确引文建立真实投影，如实呈报上游 `partial` 天花板。
@[legal_model] def art2PremiseClauseModel : LegalModel (List GeneralImplNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 2) "1"
      "在发生严重危及国家的统一、安全或者社会公共安全的动乱、暴乱或者严重骚乱，不采取非常措施不足以维护社会秩序、保护人民的生命和财产安全的紧急状态时，国家可以决定实行戒严。")
    "第2条前段规定实行戒严的紧急状态实质条件。"
    "上游全国库记录 `i_1` 引文截断至末句，前段保留逐字原文映射。"
    [.art2EmergencyPremise]

@[legal_model] def art2PremiseClauseMapping : LegalModel.EnumerationMapping art2PremiseClauseModel :=
  art2PremiseClauseModel.mapSingleExplicit
    "在发生严重危及国家的统一、安全或者社会公共安全的动乱、暴乱或者严重骚乱，不采取非常措施不足以维护社会秩序、保护人民的生命和财产安全的紧急状态时"
    [.art2EmergencyPremise]

@[legal_model] def art2DecisionClauseModel : LegalModel (List GeneralImplNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 2) "1"
      "国家可以决定实行戒严。")
    "第2条末句规定在紧急状态时国家可以决定实行戒严。"
    "仅核对第2条末句与上游 `i_1` 抽取记录。"
    [.art2DecisionPower]

@[legal_model] def art2DecisionClauseMapping : LegalModel.EnumerationMapping art2DecisionClauseModel :=
  art2DecisionClauseModel.mapSingleExplicit "国家可以决定实行戒严" [.art2DecisionPower]

@[norm_projection] def art2Projection : LegalModel.EnumerationProjection art2DecisionClauseModel :=
  art2DecisionClauseMapping.statement .authority "国家"
    (decode := art2DecisionClauseMapping.decodeExact
      "决定实行戒严"
      "国家可以决定实行戒严")
    (prerequisites :=
      ["发生严重危及国家的统一、安全或者社会公共安全的动乱、暴乱或者严重骚乱",
       "不采取非常措施不足以维护社会秩序、保护人民的生命和财产安全的紧急状态"])
    (proceduralTiming := some "紧急状态时")

@[legal_model] def art4ClauseModel : LegalModel (List GeneralImplNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 4) "1"
      "戒严期间，为保证戒严的实施和维护社会治安秩序，国家可以依照本法在戒严地区内，对宪法、法律规定的公民权利和自由的行使作出特别规定。")
    "第4条规定国家在戒严期间和戒严地区内对公民权利和自由行使作出特别规定的权限。"
    "仅核对第4条原文与结构化记录。"
    [.art4SpecialProvision]

@[legal_model] def art4ClauseMapping : LegalModel.EnumerationMapping art4ClauseModel :=
  art4ClauseModel.mapSingleExplicit
    "戒严期间，为保证戒严的实施和维护社会治安秩序，国家可以依照本法在戒严地区内，对宪法、法律规定的公民权利和自由的行使作出特别规定"
    [.art4SpecialProvision]

@[norm_projection] def art4Projection : LegalModel.EnumerationProjection art4ClauseModel :=
  art4ClauseMapping.statement .authority "国家"
    (decode := art4ClauseMapping.decodeExact
      "对宪法、法律规定的公民权利和自由的行使作出特别规定"
      "戒严期间，为保证戒严的实施和维护社会治安秩序，国家可以依照本法在戒严地区内，对宪法、法律规定的公民权利和自由的行使作出特别规定")
    (prerequisites := ["戒严期间", "为保证戒严的实施和维护社会治安秩序"])
    (territorialScope := some "戒严地区内")
    (proceduralTiming := some "戒严期间")

@[legal_model] def art5ClauseModel : LegalModel (List GeneralImplNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 5) "1"
      "戒严地区内的人民政府应当依照本法采取必要的措施，尽快恢复正常社会秩序，保障人民的生命和财产安全以及基本生活必需品的供应。")
    "第5条规定戒严地区内人民政府采取必要措施恢复秩序及保障民生安全的义务。"
    "仅核对第5条原文与结构化记录。"
    [.art5GovDuty]

@[legal_model] def art5ClauseMapping : LegalModel.EnumerationMapping art5ClauseModel :=
  art5ClauseModel.mapSingleExplicit
    "戒严地区内的人民政府应当依照本法采取必要的措施，尽快恢复正常社会秩序，保障人民的生命和财产安全以及基本生活必需品的供应"
    [.art5GovDuty]

@[norm_projection] def art5Projection : LegalModel.EnumerationProjection art5ClauseModel :=
  art5ClauseMapping.statement .duty "戒严地区内的人民政府"
    (decode := art5ClauseMapping.decodeExact
      "采取必要措施，尽快恢复正常社会秩序，保障人民的生命和财产安全以及基本生活必需品的供应"
      "戒严地区内的人民政府应当依照本法采取必要的措施，尽快恢复正常社会秩序，保障人民的生命和财产安全以及基本生活必需品的供应")
    (prerequisites := ["戒严期间"])
    (territorialScope := some "戒严地区内")

@[legal_model] def art6ClauseModel : LegalModel (List GeneralImplNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 6) "1"
      "戒严地区内的一切组织和个人，必须严格遵守戒严令和实施戒严令的规定，积极协助人民政府恢复正常社会秩序。")
    "第6条规定戒严地区内一切组织和个人遵守戒严令及协助人民政府恢复秩序的义务。"
    "仅核对第6条原文与结构化记录。"
    [.art6SubjectDuty]

@[legal_model] def art6ClauseMapping : LegalModel.EnumerationMapping art6ClauseModel :=
  art6ClauseModel.mapSingleExplicit
    "戒严地区内的一切组织和个人，必须严格遵守戒严令和实施戒严令的规定，积极协助人民政府恢复正常社会秩序"
    [.art6SubjectDuty]

@[norm_projection] def art6Projection : LegalModel.EnumerationProjection art6ClauseModel :=
  art6ClauseMapping.statement .duty "戒严地区内的一切组织和个人"
    (decode := art6ClauseMapping.decodeExact
      "严格遵守戒严令和实施戒严令的规定，积极协助人民政府恢复正常社会秩序"
      "戒严地区内的一切组织和个人，必须严格遵守戒严令和实施戒严令的规定，积极协助人民政府恢复正常社会秩序")
    (prerequisites := ["戒严期间"])
    (territorialScope := some "戒严地区内")

@[legal_model] def art7ClauseModel : LegalModel (List GeneralImplNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 7) "1"
      "国家对遵守戒严令和实施戒严令的规定的组织和个人，采取有效措施保护其合法权益不受侵犯。")
    "第7条规定国家保护遵守戒严令及实施规定的组织和个人合法权益的义务。"
    "仅核对第7条原文与结构化记录。"
    [.art7StateProtection]

@[legal_model] def art7ClauseMapping : LegalModel.EnumerationMapping art7ClauseModel :=
  art7ClauseModel.mapSingleExplicit
    "国家对遵守戒严令和实施戒严令的规定的组织和个人，采取有效措施保护其合法权益不受侵犯"
    [.art7StateProtection]

@[norm_projection] def art7Projection : LegalModel.EnumerationProjection art7ClauseModel :=
  art7ClauseMapping.statement .duty "国家"
    (decode := art7ClauseMapping.decodeExact
      "采取有效措施保护遵守戒严令和实施戒严令的规定的组织和个人的合法权益不受侵犯"
      "国家对遵守戒严令和实施戒严令的规定的组织和个人，采取有效措施保护其合法权益不受侵犯")
    (prerequisites := ["遵守戒严令和实施戒严令的规定"])

@[legal_model] def art9p1ClauseModel : LegalModel (List GeneralImplNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 9) "1"
      "全国或者个别省、自治区、直辖市的戒严，由国务院组织实施。")
    "第9条第1款规定全国或个别省级全域戒严由国务院组织实施。"
    "仅核对第9条第1款原文与结构化记录。"
    [.art9p1StateCouncilImpl]

@[legal_model] def art9p1ClauseMapping : LegalModel.EnumerationMapping art9p1ClauseModel :=
  art9p1ClauseModel.mapSingleExplicit
    "全国或者个别省、自治区、直辖市的戒严，由国务院组织实施"
    [.art9p1StateCouncilImpl]

@[norm_projection] def art9p1Projection : LegalModel.EnumerationProjection art9p1ClauseModel :=
  art9p1ClauseMapping.statement .duty "国务院"
    (decode := art9p1ClauseMapping.decodeExact
      "组织实施全国或者个别省、自治区、直辖市的戒严"
      "全国或者个别省、自治区、直辖市的戒严，由国务院组织实施")
    (prerequisites := ["全国或者个别省、自治区、直辖市的戒严"])
    (territorialScope := some "全国或者个别省、自治区、直辖市")

@[legal_model] def art9p2ProvincialClauseModel : LegalModel (List GeneralImplNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 9) "2"
      "省、自治区、直辖市的范围内部分地区的戒严，由省、自治区、直辖市人民政府组织实施；必要时，国务院可以直接组织实施。")
    "第9条第2款前段规定省内部分地区戒严由省级人民政府组织实施。"
    "仅将映射跨度限定于前段省级人民政府组织实施分句，后段由独立投影核对。"
    [.art9p2ProvincialImpl]

@[legal_model] def art9p2ProvincialClauseMapping :
    LegalModel.EnumerationMapping art9p2ProvincialClauseModel :=
  art9p2ProvincialClauseModel.mapSingleExplicit
    "省、自治区、直辖市的范围内部分地区的戒严，由省、自治区、直辖市人民政府组织实施"
    [.art9p2ProvincialImpl]

@[norm_projection] def art9p2ProvincialProjection :
    LegalModel.EnumerationProjection art9p2ProvincialClauseModel :=
  art9p2ProvincialClauseMapping.statement .duty "省、自治区、直辖市人民政府"
    (decode := art9p2ProvincialClauseMapping.decodeExact
      "组织实施省、自治区、直辖市的范围内部分地区的戒严"
      "省、自治区、直辖市的范围内部分地区的戒严，由省、自治区、直辖市人民政府组织实施")
    (prerequisites := ["省、自治区、直辖市的范围内部分地区的戒严"])
    (territorialScope := some "省、自治区、直辖市的范围内部分地区")

@[legal_model] def art9p2DirectClauseModel : LegalModel (List GeneralImplNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 9) "2"
      "必要时，国务院可以直接组织实施。")
    "第9条第2款后段规定必要时国务院可以直接组织实施省内部分地区戒严。"
    "仅核对第9条第2款后段原文与结构化记录。"
    [.art9p2StateCouncilDirect]

@[legal_model] def art9p2DirectClauseMapping :
    LegalModel.EnumerationMapping art9p2DirectClauseModel :=
  art9p2DirectClauseModel.mapSingleExplicit
    "必要时，国务院可以直接组织实施"
    [.art9p2StateCouncilDirect]

@[norm_projection] def art9p2DirectProjection :
    LegalModel.EnumerationProjection art9p2DirectClauseModel :=
  art9p2DirectClauseMapping.statement .authority "国务院"
    (decode := art9p2DirectClauseMapping.decodeExact
      "直接组织实施省、自治区、直辖市的范围内部分地区的戒严"
      "必要时，国务院可以直接组织实施")
    (prerequisites := ["必要时"])
    (territorialScope := some "省、自治区、直辖市的范围内部分地区")

@[legal_model] def art9p3ClauseModel : LegalModel (List GeneralImplNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 9) "3"
      "组织实施戒严的机关称为戒严实施机关。")
    "第9条第3款定义戒严实施机关。"
    "仅核对第9条第3款原文与结构化记录。"
    [.art9p3ImplementingOrganDef]

@[legal_model] def art9p3ClauseMapping : LegalModel.EnumerationMapping art9p3ClauseModel :=
  art9p3ClauseModel.mapSingleExplicit
    "组织实施戒严的机关称为戒严实施机关"
    [.art9p3ImplementingOrganDef]

@[norm_projection] def art9p3Projection : LegalModel.EnumerationProjection art9p3ClauseModel :=
  art9p3ClauseMapping.statement .composition "组织实施戒严的机关"
    (decode := art9p3ClauseMapping.decodeExact
      "称为戒严实施机关"
      "组织实施戒严的机关称为戒严实施机关")

@[legal_model] def art10p1BuildClauseModel : LegalModel (List GeneralImplNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 10) "1"
      "戒严实施机关建立戒严指挥机构，由戒严指挥机构协调执行戒严任务的有关方面的行动，统一部署和实施戒严措施。")
    "第10条第1款前段规定戒严实施机关建立戒严指挥机构。"
    "仅将映射跨度限定于前段建立指挥机构分句，后段由独立投影核对。"
    [.art10p1BuildCommand]

@[legal_model] def art10p1BuildClauseMapping :
    LegalModel.EnumerationMapping art10p1BuildClauseModel :=
  art10p1BuildClauseModel.mapSingleExplicit
    "戒严实施机关建立戒严指挥机构"
    [.art10p1BuildCommand]

@[norm_projection] def art10p1BuildProjection :
    LegalModel.EnumerationProjection art10p1BuildClauseModel :=
  art10p1BuildClauseMapping.statement .duty "戒严实施机关"
    (decode := art10p1BuildClauseMapping.decodeExact
      "建立戒严指挥机构"
      "戒严实施机关建立戒严指挥机构")
    (prerequisites := ["戒严期间"])

@[legal_model] def art10p1DeployClauseModel : LegalModel (List GeneralImplNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 10) "1"
      "由戒严指挥机构协调执行戒严任务的有关方面的行动，统一部署和实施戒严措施。")
    "第10条第1款后段规定戒严指挥机构协调有关方面行动并统一部署实施戒严措施。"
    "仅核对第10条第1款后段原文与结构化记录。"
    [.art10p1CommandDeploy]

@[legal_model] def art10p1DeployClauseMapping :
    LegalModel.EnumerationMapping art10p1DeployClauseModel :=
  art10p1DeployClauseModel.mapSingleExplicit
    "由戒严指挥机构协调执行戒严任务的有关方面的行动，统一部署和实施戒严措施"
    [.art10p1CommandDeploy]

@[norm_projection] def art10p1DeployProjection :
    LegalModel.EnumerationProjection art10p1DeployClauseModel :=
  art10p1DeployClauseMapping.statement .authority "戒严指挥机构"
    (decode := art10p1DeployClauseMapping.decodeExact
      "协调执行戒严任务的有关方面的行动，统一部署和实施戒严措施"
      "由戒严指挥机构协调执行戒严任务的有关方面的行动，统一部署和实施戒严措施")
    (prerequisites := ["戒严期间"])

@[legal_model] def art10p2ClauseModel : LegalModel (List GeneralImplNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 10) "2"
      "执行戒严任务的人民解放军，在戒严指挥机构的统一部署下，由中央军事委员会指定的军事机关实施指挥。")
    "第10条第2款规定执行戒严任务的人民解放军在戒严指挥机构统一部署下由中央军委指定军事机关指挥。"
    "仅核对第10条第2款原文与结构化记录。"
    [.art10p2PlaCommand]

@[legal_model] def art10p2ClauseMapping : LegalModel.EnumerationMapping art10p2ClauseModel :=
  art10p2ClauseModel.mapSingleExplicit
    "执行戒严任务的人民解放军，在戒严指挥机构的统一部署下，由中央军事委员会指定的军事机关实施指挥"
    [.art10p2PlaCommand]

@[norm_projection] def art10p2Projection : LegalModel.EnumerationProjection art10p2ClauseModel :=
  art10p2ClauseMapping.statement .authority "中央军事委员会指定的军事机关"
    (decode := art10p2ClauseMapping.decodeExact
      "对执行戒严任务的人民解放军实施指挥"
      "执行戒严任务的人民解放军，在戒严指挥机构的统一部署下，由中央军事委员会指定的军事机关实施指挥")
    (prerequisites := ["在戒严指挥机构的统一部署下"])

@[legal_model] def art11ClauseModel : LegalModel (List GeneralImplNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 11) "1"
      "戒严令应当规定戒严的地域范围、起始时间、实施机关等事项。")
    "第11条规定戒严令应当载明戒严地域范围、起始时间、实施机关等事项。"
    "仅核对第11条原文与结构化记录。"
    [.art11OrderContents]

@[legal_model] def art11ClauseMapping : LegalModel.EnumerationMapping art11ClauseModel :=
  art11ClauseModel.mapSingleExplicit
    "戒严令应当规定戒严的地域范围、起始时间、实施机关等事项"
    [.art11OrderContents]

@[norm_projection] def art11Projection : LegalModel.EnumerationProjection art11ClauseModel :=
  art11ClauseMapping.statement .duty "戒严令"
    (decode := art11ClauseMapping.decodeExact
      "规定戒严的地域范围、起始时间、实施机关等事项"
      "戒严令应当规定戒严的地域范围、起始时间、实施机关等事项")

/-! ## 匿名回归检验 -/

example :
    martialLawDecisionAllowed
      ⟨fun e => if e = .riot then .established else .negated,
       fun i => if i = .publicSafety then .established else .negated,
       .established, .established, .established⟩ = .established ∧
    martialLawDecisionAllowed
      ⟨fun _ => .negated,
       fun _ => .established,
       .established, .established, .established⟩ = .negated ∧
    martialLawDecisionAllowed
      ⟨fun e => if e = .turmoil then .undetermined else .negated,
       fun _ => .established,
       .established, .established, .established⟩ = .undetermined := by decide

example :
    specialRightsRuleAllowed ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    specialRightsRuleAllowed ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    lawfulRightsProtectionDue .established .undetermined = .undetermined := by decide

example :
    martialOrderContainsRequired (fun | .otherMatters => .undetermined | _ => .established) = .established ∧
    martialOrderContainsRequired (fun | .startTime => .negated | _ => .established) = .negated := by decide

end CnLaw.Semantics.Constitutional.MartialLaw.GeneralAndImplementation
