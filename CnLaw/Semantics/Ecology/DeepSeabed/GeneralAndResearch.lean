import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国深海海底区域资源勘探开发法》总则、环境保护、科研调查、监督与附则

- **官方正式法名**：《中华人民共和国深海海底区域资源勘探开发法》（全国目录 `cn_07_017`）
- **版本与施行日**：2016年2月26日第十二届全国人民代表大会常务委员会第十九次会议通过（权威版别键 `2016-02-26`），自2016年5月1日起施行（现行唯一版本，未修正）。
- **官方来源**：全国人大网 `http://www.npc.gov.cn/npc/c2/c10134/201905/t20190521_290521.html`（已与仓库固定镜像 `lexifina/china-law@8cfb75cf` 逐字核对一致）。
- **本模块建模条款**（与同目录 `Activities.lean`、`PermitAndLiability.lean` 合构全法 29 条完整覆盖）：
  1. 第一章总则（第1至6条）：立法目的、适用主体与深海海底区域界定、基本原则与正当权益保护（及第2条与第3条活动范围差异）、国家规划与政策措施、国务院海洋主管部门与其他有关部门职责分工、国际合作六大领域；
  2. 第三章环境保护补全（第12、14条，第13条见 `Activities.lean`）：合理可行范围内利用先进技术防治污染与其他危害、稀有脆弱生态系统与濒危物种生存环境及生物多样性保护；
  3. 第四章科研与资源调查补全（第15至17条，第18条见 `Activities.lean`）：深海科研与人才培养及企业研发支持、深海公共平台建设运行与共享机制、深海科学普及的设施开放与多元方式；
  4. 第五章监督检查补全（第19条，第20至22条见 `Activities.lean`）：国务院海洋主管部门对承包者勘探、开发活动的监督检查法定职责；
  5. 第七章附则（第27至29条）：勘探/开发/资源调查三项法定用语界定及商业目的边界、资源开发活动涉税转致范围边界、2016年5月1日精确公历施行边界。

## 建模口径与边界
- 所有法律判断严格使用三值 `FactStatus`（`.established` / `.negated` / `.undetermined`），主体或前置场景未确证时返回 `.undetermined`，绝不将未核定证据推定为成立或否定。
- 第29条施行日期采用 `CnLaw.TimePeriod.Ymd` 精确公历日期比较，非法日期失败关闭返回 `.undetermined`；本法未纳入 `ValidityEvents` 静态登记表，故不伪造 `@[legal_validity_event]`。
- 本模块仅建模法定规则要件与边界关系，不替代主管部门规章、税收实体法或国际海底管理局合同细则的个案裁量。
-/

namespace CnLaw.Semantics.DeepSeabed.GeneralAndResearch

open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_auxiliary "三值计算的作用域保护，仅在上下文确证时读取结果。"]
private def withinScope (context result : FactStatus) : FactStatus :=
  if context = .established then result else .undetermined

@[legal_auxiliary "作用域保护确证当且仅当上下文与结果均确证。"]
private theorem scope_established_iff (c r : FactStatus) :
    withinScope c r = .established ↔ c = .established ∧ r = .established := by
  cases c <;> simp [withinScope]

@[legal_auxiliary "作用域保护否定当且仅当上下文确证且结果否定。"]
private theorem scope_negated_iff (c r : FactStatus) :
    withinScope c r = .negated ↔ c = .established ∧ r = .negated := by
  cases c <;> simp [withinScope]

@[legal_auxiliary "三值列表析取：至少一项确证则确证，全部否定则否定，否则未决。"]
private def factAny : List FactStatus → FactStatus
  | [] => .negated
  | x :: xs => x.or (factAny xs)

@[legal_auxiliary "三值析取确证引理。"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值析取否定引理。"]
private theorem or_negated_iff (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值合取否定引理。"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值合取列表确证当且仅当全部元素确证。"]
private theorem all_established_iff (xs : List FactStatus) :
    FactStatus.all xs = .established ↔ ∀ x ∈ xs, x = .established := by
  induction xs with
  | nil => simp [FactStatus.all]
  | cons x xs ih => simp [FactStatus.all, FactStatus.and_eq_established_iff, ih]

@[legal_auxiliary "三值合取列表否定当且仅当存在否定元素。"]
private theorem all_negated_iff (xs : List FactStatus) :
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated := by
  induction xs with
  | nil => simp [FactStatus.all]
  | cons x xs ih =>
    rw [FactStatus.all, and_negated_iff, ih]
    constructor
    · rintro (h | ⟨y, hy, rfl⟩)
      · exact ⟨x, List.mem_cons_self, h⟩
      · exact ⟨_, List.mem_cons_of_mem _ hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inl rfl
      · exact Or.inr ⟨_, hy, rfl⟩

@[legal_auxiliary "三值析取列表确证当且仅当存在确证元素。"]
private theorem factAny_established_iff (xs : List FactStatus) :
    factAny xs = .established ↔ ∃ x ∈ xs, x = .established := by
  induction xs with
  | nil => simp [factAny]
  | cons x xs ih =>
    rw [factAny, or_established_iff, ih]
    constructor
    · rintro (h | ⟨y, hy, rfl⟩)
      · exact ⟨x, List.mem_cons_self, h⟩
      · exact ⟨_, List.mem_cons_of_mem _ hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inl rfl
      · exact Or.inr ⟨_, hy, rfl⟩

@[legal_auxiliary "三值析取列表否定当且仅当全部元素否定。"]
private theorem factAny_negated_iff (xs : List FactStatus) :
    factAny xs = .negated ↔ ∀ x ∈ xs, x = .negated := by
  induction xs with
  | nil => simp [factAny]
  | cons x xs ih => simp [factAny, or_negated_iff, ih]

/-! ## 一、第一章总则（第1至6条） -/

/-- 第1条明列的五项立法目标。 -/
@[legal_model, legal_non_action] inductive Art1Objective where
  | regulateExplorationDev
  | advanceResearchSurvey
  | protectMarineEnv
  | promoteSustainableUse
  | safeguardCommonInterests
  deriving DecidableEq, Repr

@[legal_model] def art1Objectives : LegalModel (List Art1Objective) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_017", "2016-02-26"⟩ (.ordinary 1) "1"
    "为了规范深海海底区域资源勘探、开发活动，推进深海科学技术研究、资源调查，保护海洋环境，促进深海海底区域资源可持续利用，维护人类共同利益，制定本法。").literalModel
    "第1条明列规范勘探开发、推进科研调查、保护海洋环境、促进资源可持续利用与维护人类共同利益五项立法目标。"
    "仅绑定第1条五项立法目标，不据此直接创设具体许可或罚则。"
    [.regulateExplorationDev, .advanceResearchSurvey, .protectMarineEnv,
     .promoteSustainableUse, .safeguardCommonInterests]

@[legal_model] def art1ObjectivesMap : LegalModel.EnumerationMapping art1Objectives :=
  art1Objectives.mapAtoms
    [("规范深海海底区域资源勘探、开发活动", .regulateExplorationDev),
     ("推进深海科学技术研究、资源调查", .advanceResearchSurvey),
     ("保护海洋环境", .protectMarineEnv),
     ("促进深海海底区域资源可持续利用", .promoteSustainableUse),
     ("维护人类共同利益", .safeguardCommonInterests)]

/-- 第1条：判断制度或举措是否同时符合五项立法目的。 -/
@[legal_model] def legislativePurpose : LegalModel ((Art1Objective → FactStatus) → FactStatus) :=
  art1Objectives.withExpected
    (fun aligned => FactStatus.all (art1Objectives.expected.map aligned))
    (conclusion := "各项立法目的逐项核查，全部确证则整体契合，任一项被否定则整体不契合。")

theorem legislativePurpose_iff (f : Art1Objective → FactStatus) :
    (legislativePurpose.expected f = .established ↔ ∀ obj, f obj = .established) ∧
    (legislativePurpose.expected f = .negated ↔ ∃ obj, f obj = .negated) := by
  have hmem (o : Art1Objective) : o ∈ art1Objectives.expected := by cases o <;> decide
  constructor
  · change FactStatus.all (art1Objectives.expected.map f) = .established ↔ _
    simp [all_established_iff, hmem]
  · change FactStatus.all (art1Objectives.expected.map f) = .negated ↔ _
    simp [all_negated_iff, hmem]

/-- 第2条第1款明列的三类适用主体（均受中华人民共和国国籍/属人限定）。 -/
@[legal_model, legal_non_action] inductive Art2Subject where
  | citizen
  | legalPerson
  | otherOrg
  deriving DecidableEq, Repr

@[legal_model] def art2Subjects : LegalModel (List Art2Subject) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_017", "2016-02-26"⟩ (.ordinary 2) "1"
    "中华人民共和国的公民、法人或者其他组织从事深海海底区域资源勘探、开发和相关环境保护、科学技术研究、资源调查活动，适用本法。").literalModel
    "第2条第1款适用于中华人民共和国的公民、法人或者其他组织。"
    "仅列属人主体类别，是否具有中国国籍或依法在我国设立由外部核定。"
    [.citizen, .legalPerson, .otherOrg]

@[legal_model] def art2SubjectsMap : LegalModel.EnumerationMapping art2Subjects :=
  art2Subjects.mapAtoms
    [("公民", .citizen),
     ("法人", .legalPerson),
     ("其他组织", .otherOrg)]

/-- 第2条第1款明列的五类受本法调整的深海活动。 -/
@[legal_model, legal_non_action] inductive Art2Activity where
  | exploration
  | development
  | relatedEnvProtection
  | sciTechResearch
  | resourceSurvey
  deriving DecidableEq, Repr

@[legal_model] def art2Activities : LegalModel (List Art2Activity) :=
  art2Subjects.withExpected
    [.exploration, .development, .relatedEnvProtection, .sciTechResearch, .resourceSurvey]
    (conclusion := "第2条第1款列举深海海底区域资源勘探、开发、相关环境保护、科学技术研究与资源调查五类活动。")
    (scopeNote := "从事其中任一深海海底区域活动且满足中国主体要件即适用本法。")

@[legal_model] def art2ActivitiesMap : LegalModel.EnumerationMapping art2Activities :=
  art2Activities.mapAtoms
    [("勘探", .exploration),
     ("开发", .development),
     ("相关环境保护", .relatedEnvProtection),
     ("科学技术研究", .sciTechResearch),
     ("资源调查", .resourceSurvey)]

/-- 第2条第2款明列的深海海底区域三项地质层位。 -/
@[legal_model, legal_non_action] inductive Art2GeologicZone where
  | seabed
  | oceanFloor
  | subsoil
  deriving DecidableEq, Repr

@[legal_model] def art2Zones : LegalModel (List Art2GeologicZone) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_017", "2016-02-26"⟩ (.ordinary 2) "2"
    "本法所称深海海底区域，是指中华人民共和国和其他国家管辖范围以外的海床、洋底及其底土。").literalModel
    "深海海底区域须位于中华人民共和国及其他国家管辖范围以外，且属于海床、洋底或其底土。"
    "仅刻画第2条第2款空间与管辖排除要件，具体大陆架外部界限由国际海洋法与外部测绘核定。"
    [.seabed, .oceanFloor, .subsoil]

@[legal_model] def art2ZonesMap : LegalModel.EnumerationMapping art2Zones :=
  art2Zones.mapAtoms
    [("海床", .seabed),
     ("洋底", .oceanFloor),
     ("底土", .subsoil)]

/-- 第2条第2款：判定某地理区域是否属于本法所称“深海海底区域”。 -/
@[legal_model] def isDeepSeabedArea :
    LegalModel (FactStatus → FactStatus → (Art2GeologicZone → FactStatus) → FactStatus) :=
  art2Zones.withExpected
    (fun outsidePrc outsideOtherStates inZone =>
      (outsidePrc.and outsideOtherStates).and (factAny (art2Zones.expected.map inZone)))
    (conclusion := "须同时位于中国管辖范围以外、其他国家管辖范围以外，并属于海床、洋底或底土之一。")

theorem isDeepSeabedArea_iff (outPrc outOther : FactStatus) (z : Art2GeologicZone → FactStatus) :
    (isDeepSeabedArea.expected outPrc outOther z = .established ↔
      outPrc = .established ∧ outOther = .established ∧
      (z .seabed = .established ∨ z .oceanFloor = .established ∨ z .subsoil = .established)) ∧
    (isDeepSeabedArea.expected outPrc outOther z = .negated ↔
      outPrc = .negated ∨ outOther = .negated ∨
      (z .seabed = .negated ∧ z .oceanFloor = .negated ∧ z .subsoil = .negated)) := by
  constructor
  · change ((outPrc.and outOther).and (factAny [z .seabed, z .oceanFloor, z .subsoil])) = .established ↔ _
    simp [factAny, FactStatus.and_eq_established_iff, or_established_iff, and_assoc]
  · change ((outPrc.and outOther).and (factAny [z .seabed, z .oceanFloor, z .subsoil])) = .negated ↔ _
    simp [factAny, and_negated_iff, or_negated_iff, or_assoc]

/-- 第2条第1款：判定本法是否适用于特定主体在特定区域从事的深海活动。 -/
@[legal_model] def statuteApplies :
    LegalModel (FactStatus → Art2Subject → FactStatus → (Art2Activity → FactStatus) → FactStatus) :=
  art2Subjects.withExpected
    (fun prcAffiliation subject inDeepSeabed activity =>
      (prcAffiliation.and (.ofBool (art2Subjects.expected.contains subject))).and
        (inDeepSeabed.and (factAny (art2Activities.expected.map activity))))
    (conclusion := "须同时满足中国主体身份、位于深海海底区域及从事五类法定活动之一方适用本法。")

theorem statuteApplies_iff (prc : FactStatus) (s : Art2Subject) (area : FactStatus)
    (act : Art2Activity → FactStatus) :
    (statuteApplies.expected prc s area act = .established ↔
      prc = .established ∧ area = .established ∧ ∃ a, act a = .established) ∧
    (statuteApplies.expected prc s area act = .negated ↔
      prc = .negated ∨ area = .negated ∨ ∀ a, act a = .negated) := by
  have hs : art2Subjects.expected.contains s = true := by cases s <;> decide
  have hmem (a : Art2Activity) : a ∈ art2Activities.expected := by cases a <;> decide
  constructor
  · change ((prc.and (.ofBool (art2Subjects.expected.contains s))).and
      (area.and (factAny (art2Activities.expected.map act)))) = .established ↔ _
    rw [hs]
    simp [FactStatus.ofBool, FactStatus.and_established,
      FactStatus.and_eq_established_iff, factAny_established_iff, hmem]
  · change ((prc.and (.ofBool (art2Subjects.expected.contains s))).and
      (area.and (factAny (art2Activities.expected.map act)))) = .negated ↔ _
    rw [hs]
    simp [FactStatus.ofBool, FactStatus.and_established,
      and_negated_iff, factAny_negated_iff, hmem]

/-- 第2条管辖边界定理：位于中国或其他国家管辖海域内的活动，不落入本法适用范围。 -/
theorem domestic_or_foreign_jurisdiction_excluded (prc : FactStatus) (s : Art2Subject)
    (outPrc outOther : FactStatus) (z : Art2GeologicZone → FactStatus)
    (act : Art2Activity → FactStatus)
    (h : outPrc = .negated ∨ outOther = .negated) :
    statuteApplies.expected prc s (isDeepSeabedArea.expected outPrc outOther z) act = .negated := by
  rw [(statuteApplies_iff _ _ _ _).2]
  right; left
  rw [(isDeepSeabedArea_iff _ _ _).2]
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- 第3条第1款明列的四项基本原则。 -/
@[legal_model, legal_non_action] inductive Art3Principle where
  | peacefulUse
  | cooperativeSharing
  | environmentalProtection
  | commonInterests
  deriving DecidableEq, Repr

@[legal_model] def art3Principles : LegalModel (List Art3Principle) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_017", "2016-02-26"⟩ (.ordinary 3) "1"
    "深海海底区域资源勘探、开发活动应当坚持和平利用、合作共享、保护环境、维护人类共同利益的原则。").literalModel
    "深海海底区域资源勘探、开发活动须坚持和平利用、合作共享、保护环境、维护人类共同利益四项原则。"
    "仅核第3条第1款针对勘探、开发活动的基本原则遵守。"
    [.peacefulUse, .cooperativeSharing, .environmentalProtection, .commonInterests]

@[legal_model] def art3PrinciplesMap : LegalModel.EnumerationMapping art3Principles :=
  art3Principles.mapAtoms
    [("和平利用", .peacefulUse),
     ("合作共享", .cooperativeSharing),
     ("保护环境", .environmentalProtection),
     ("维护人类共同利益", .commonInterests)]

/-- 第3条第1款：在确证属于深海海底区域资源勘探或开发活动时，逐项核查四项基本原则。 -/
@[legal_model] def principlesComplied :
    LegalModel (FactStatus → (Art3Principle → FactStatus) → FactStatus) :=
  art3Principles.withExpected
    (fun isExplorationOrDev adhered =>
      withinScope isExplorationOrDev (FactStatus.all (art3Principles.expected.map adhered)))
    (conclusion := "从事深海海底区域资源勘探、开发活动时，四项基本原则缺一不可。")

theorem principlesComplied_iff (inScope : FactStatus) (p : Art3Principle → FactStatus) :
    (principlesComplied.expected inScope p = .established ↔
      inScope = .established ∧ ∀ k, p k = .established) ∧
    (principlesComplied.expected inScope p = .negated ↔
      inScope = .established ∧ ∃ k, p k = .negated) := by
  have hmem (k : Art3Principle) : k ∈ art3Principles.expected := by cases k <;> decide
  constructor
  · change withinScope inScope (FactStatus.all (art3Principles.expected.map p)) = .established ↔ _
    simp [scope_established_iff, all_established_iff, hmem]
  · change withinScope inScope (FactStatus.all (art3Principles.expected.map p)) = .negated ↔ _
    simp [scope_negated_iff, all_negated_iff, hmem]

/-- 第3条第2款明列受国家保护正当权益的三类深海活动。 -/
@[legal_model, legal_non_action] inductive Art3ProtectedActivity where
  | exploration
  | development
  | resourceSurvey
  deriving DecidableEq, Repr

@[legal_model] def art3ProtectedActivities : LegalModel (List Art3ProtectedActivity) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_017", "2016-02-26"⟩ (.ordinary 3) "2"
    "国家保护从事深海海底区域资源勘探、开发和资源调查活动的中华人民共和国公民、法人或者其他组织的正当权益。").literalModel
    "国家保护从事深海海底区域资源勘探、开发和资源调查活动的中国公民、法人或者其他组织的正当权益。"
    "第3条第2款明列勘探、开发、资源调查三类活动，未单列第2条第1款中的相关环境保护与科学技术研究。"
    [.exploration, .development, .resourceSurvey]

@[legal_model] def art3ProtectedActivitiesMap : LegalModel.EnumerationMapping art3ProtectedActivities :=
  art3ProtectedActivities.mapAtoms
    [("勘探", .exploration),
     ("开发", .development),
     ("资源调查", .resourceSurvey)]

/-- 第3条第2款：判定主体是否属于本款明文保护正当权益的对象。 -/
@[legal_model] def legitimateRightsProtected :
    LegalModel (FactStatus → Art2Subject → (Art3ProtectedActivity → FactStatus) → FactStatus → FactStatus) :=
  art3ProtectedActivities.withExpected
    (fun prcAffiliation subject engaged legitimateInterest =>
      (prcAffiliation.and (.ofBool (art2Subjects.expected.contains subject))).and
        ((factAny (art3ProtectedActivities.expected.map engaged)).and legitimateInterest))
    (conclusion := "中国公民、法人或其他组织从事勘探、开发或资源调查活动且涉及正当权益的，受国家保护。")

theorem legitimateRightsProtected_iff (prc : FactStatus) (s : Art2Subject)
    (e : Art3ProtectedActivity → FactStatus) (legit : FactStatus) :
    (legitimateRightsProtected.expected prc s e legit = .established ↔
      prc = .established ∧ (∃ a, e a = .established) ∧ legit = .established) ∧
    (legitimateRightsProtected.expected prc s e legit = .negated ↔
      prc = .negated ∨ (∀ a, e a = .negated) ∨ legit = .negated) := by
  have hs : art2Subjects.expected.contains s = true := by cases s <;> decide
  have hmem (a : Art3ProtectedActivity) : a ∈ art3ProtectedActivities.expected := by cases a <;> decide
  constructor
  · change ((prc.and (.ofBool (art2Subjects.expected.contains s))).and
      ((factAny (art3ProtectedActivities.expected.map e)).and legit)) = .established ↔ _
    rw [hs]
    simp [FactStatus.ofBool, FactStatus.and_established,
      FactStatus.and_eq_established_iff, factAny_established_iff, hmem]
  · change ((prc.and (.ofBool (art2Subjects.expected.contains s))).and
      ((factAny (art3ProtectedActivities.expected.map e)).and legit)) = .negated ↔ _
    rw [hs]
    simp [FactStatus.ofBool, FactStatus.and_established,
      and_negated_iff, factAny_negated_iff, hmem]

/-- 第2条第1款与第3条第2款法定活动范围对照：从事纯粹深海科学技术研究或相关环境保护活动适用本法，但不在第3条第2款明列三类活动之内。 -/
theorem art2_vs_art3_activity_scope_gap :
    statuteApplies.expected .established .legalPerson .established
      (fun | .sciTechResearch => .established | _ => .negated) = .established ∧
    legitimateRightsProtected.expected .established .legalPerson
      (fun _ => .negated) .established = .negated := by
  decide

/-- 第4条：国家制定规划并采取经济、技术政策措施提升勘探开发与环保能力。 -/
@[legal_model] structure Art4StateMeasures where
  explorationDevPlan : FactStatus
  economicPolicyMeasures : FactStatus
  technicalPolicyMeasures : FactStatus
  encourageResearchAndSurvey : FactStatus
  enhanceCapability : FactStatus

@[legal_model] def statePlanningAndPolicy : LegalModel (FactStatus → Art4StateMeasures → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_017", "2016-02-26"⟩ (.ordinary 4) "1"
    "国家制定有关深海海底区域资源勘探、开发规划，并采取经济、技术政策和措施，鼓励深海科学技术研究和资源调查，提升资源勘探、开发和海洋环境保护的能力。").literalModel
    "国家通过规划制定、经济技术政策措施、鼓励科研调查与能力提升四环节统筹推进深海事业。"
    "仅刻画第4条国家政策与规划义务构成要件，不设定具体规划期限或财政标准。"
    (fun stateActor m =>
      withinScope stateActor
        (.all [m.explorationDevPlan, m.economicPolicyMeasures, m.technicalPolicyMeasures,
          m.encourageResearchAndSurvey, m.enhanceCapability]))

theorem statePlanningAndPolicy_iff (s : FactStatus) (m : Art4StateMeasures) :
    (statePlanningAndPolicy.expected s m = .established ↔
      s = .established ∧ m.explorationDevPlan = .established ∧
      m.economicPolicyMeasures = .established ∧ m.technicalPolicyMeasures = .established ∧
      m.encourageResearchAndSurvey = .established ∧ m.enhanceCapability = .established) ∧
    (statePlanningAndPolicy.expected s m = .negated ↔
      s = .established ∧ (m.explorationDevPlan = .negated ∨
      m.economicPolicyMeasures = .negated ∨ m.technicalPolicyMeasures = .negated ∨
      m.encourageResearchAndSurvey = .negated ∨ m.enhanceCapability = .negated)) := by
  constructor
  · change withinScope s (.all _) = .established ↔ _
    simp [scope_established_iff, FactStatus.all, FactStatus.and_eq_established_iff]
  · change withinScope s (.all _) = .negated ↔ _
    simp [scope_negated_iff, FactStatus.all, and_negated_iff]

/-- 第5条：国务院海洋主管部门负责监督管理的三类深海活动。 -/
@[legal_model, legal_non_action] inductive Art5SupervisedActivity where
  | exploration
  | development
  | resourceSurvey
  deriving DecidableEq, Repr

@[legal_model] def art5SupervisedActivities : LegalModel (List Art5SupervisedActivity) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_017", "2016-02-26"⟩ (.ordinary 5) "1"
    "国务院海洋主管部门负责对深海海底区域资源勘探、开发和资源调查活动的监督管理。国务院其他有关部门按照国务院规定的职责负责相关管理工作。").literalModel
    "国务院海洋主管部门负责对深海海底区域资源勘探、开发和资源调查活动的监督管理；国务院其他有关部门按国务院规定职责分工管理。"
    "仅核第5条两类中央部门的职权划分边界，不涵盖地方政府职责。"
    [.exploration, .development, .resourceSurvey]

@[legal_model] def art5SupervisedActivitiesMap : LegalModel.EnumerationMapping art5SupervisedActivities :=
  art5SupervisedActivities.mapAtoms
    [("勘探", .exploration),
     ("开发", .development),
     ("资源调查", .resourceSurvey)]

/-- 第5条前句：国务院海洋主管部门对明列三类活动的监督管理职权。 -/
@[legal_model] def oceanAuthoritySupervision :
    LegalModel (FactStatus → Art5SupervisedActivity → FactStatus → FactStatus) :=
  art5SupervisedActivities.withExpected
    (fun isOceanAuthority activity inDeepSeabed =>
      (isOceanAuthority.and (.ofBool (art5SupervisedActivities.expected.contains activity))).and
        inDeepSeabed)
    (conclusion := "国务院海洋主管部门对深海海底区域资源勘探、开发和资源调查活动享有并承担监督管理职责。")

/-- 第5条后句：国务院其他有关部门按国务院规定职责负责相关管理工作。 -/
@[legal_model] def otherDepartmentsManagement :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  art5SupervisedActivities.withExpected
    (fun isOtherStateCouncilDept withinPrescribedDuty relatedManagement =>
      withinScope isOtherStateCouncilDept (withinPrescribedDuty.and relatedManagement))
    (conclusion := "国务院其他有关部门须以国务院规定的职责为边界负责相关管理工作。")

theorem oceanAuthoritySupervision_iff (a : FactStatus) (act : Art5SupervisedActivity) (area : FactStatus) :
    (oceanAuthoritySupervision.expected a act area = .established ↔
      a = .established ∧ area = .established) ∧
    (oceanAuthoritySupervision.expected a act area = .negated ↔
      a = .negated ∨ area = .negated) := by
  cases a <;> cases act <;> cases area <;> decide

theorem otherDepartmentsManagement_iff (d duty rel : FactStatus) :
    (otherDepartmentsManagement.expected d duty rel = .established ↔
      d = .established ∧ duty = .established ∧ rel = .established) ∧
    (otherDepartmentsManagement.expected d duty rel = .negated ↔
      d = .established ∧ (duty = .negated ∨ rel = .negated)) := by
  cases d <;> cases duty <;> cases rel <;> decide

/-- 第6条明列国家鼓励和支持开展国际合作的六大领域。 -/
@[legal_model, legal_non_action] inductive Art6CoopField where
  | exploration
  | development
  | relatedEnvProtection
  | resourceSurvey
  | sciTechResearch
  | educationTraining
  deriving DecidableEq, Repr

@[legal_model] def art6CoopFields : LegalModel (List Art6CoopField) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_017", "2016-02-26"⟩ (.ordinary 6) "1"
    "国家鼓励和支持在深海海底区域资源勘探、开发和相关环境保护、资源调查、科学技术研究和教育培训等方面，开展国际合作。").literalModel
    "国家鼓励和支持在勘探、开发、相关环境保护、资源调查、科学技术研究和教育培训等领域开展国际合作。"
    "“等方面”属开放列举，未明列领域由外部核定是否纳入。"
    [.exploration, .development, .relatedEnvProtection, .resourceSurvey,
     .sciTechResearch, .educationTraining]

@[legal_model] def art6CoopFieldsMap : LegalModel.EnumerationMapping art6CoopFields :=
  art6CoopFields.mapAtoms
    [("勘探", .exploration),
     ("开发", .development),
     ("相关环境保护", .relatedEnvProtection),
     ("资源调查", .resourceSurvey),
     ("科学技术研究", .sciTechResearch),
     ("教育培训", .educationTraining)]

/-- 第6条：判定合作项目是否属于国家鼓励支持的深海国际合作范围。 -/
@[legal_model] def intlCooperationSupported :
    LegalModel (FactStatus → (Art6CoopField → FactStatus) → FactStatus → FactStatus) :=
  art6CoopFields.withExpected
    (fun isInternational fieldMatch otherRelatedField =>
      isInternational.and ((art6CoopFields.expected.map fieldMatch).foldr FactStatus.or otherRelatedField))
    (conclusion := "属于国际合作且落在六大明列领域或其他相关方面之一的，属国家鼓励支持范围。")

theorem intlCooperationSupported_iff (intl extra : FactStatus) (f : Art6CoopField → FactStatus) :
    intlCooperationSupported.expected intl f extra = .established ↔
      intl = .established ∧ ((∃ k, f k = .established) ∨ extra = .established) := by
  change intl.and (([.exploration, .development, .relatedEnvProtection, .resourceSurvey,
    .sciTechResearch, .educationTraining].map f).foldr FactStatus.or extra) = .established ↔ _
  simp only [FactStatus.and_eq_established_iff, List.map, List.foldr, or_established_iff]
  constructor
  · rintro ⟨hi, h1 | h2 | h3 | h4 | h5 | h6 | he⟩
    · exact ⟨hi, Or.inl ⟨.exploration, h1⟩⟩
    · exact ⟨hi, Or.inl ⟨.development, h2⟩⟩
    · exact ⟨hi, Or.inl ⟨.relatedEnvProtection, h3⟩⟩
    · exact ⟨hi, Or.inl ⟨.resourceSurvey, h4⟩⟩
    · exact ⟨hi, Or.inl ⟨.sciTechResearch, h5⟩⟩
    · exact ⟨hi, Or.inl ⟨.educationTraining, h6⟩⟩
    · exact ⟨hi, Or.inr he⟩
  · rintro ⟨hi, ⟨k, hk⟩ | he⟩
    · exact ⟨hi, by cases k <;> simp [hk]⟩
    · exact ⟨hi, by simp [he]⟩

/-! ## 二、第三章环境保护补全（第12、14条） -/

/-- 第12条：承包者在合理、可行范围内利用可获得的先进技术防治污染与其他危害。 -/
@[legal_model] structure Art12PreventionFacts where
  withinReasonableFeasible : FactStatus
  usesAvailableAdvancedTech : FactStatus
  takesNecessaryMeasures : FactStatus
  preventsReducesControlsHarm : FactStatus

@[legal_model] def pollutionPrevention :
    LegalModel (FactStatus → Art12PreventionFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_017", "2016-02-26"⟩ (.ordinary 12) "1"
    "承包者应当在合理、可行的范围内，利用可获得的先进技术，采取必要措施，防止、减少、控制勘探、开发区域内的活动对海洋环境造成的污染和其他危害。").literalModel
    "承包者在合理、可行范围内须利用可获得的先进技术并采取必要措施，防止、减少、控制海洋环境污染和其他危害。"
    "仅核第12条正面防治义务；违反本条并造成污染损害的行政处罚见 PermitAndLiability 第26条。"
    (fun contractor p =>
      withinScope contractor
        (.all [p.withinReasonableFeasible, p.usesAvailableAdvancedTech,
          p.takesNecessaryMeasures, p.preventsReducesControlsHarm]))

theorem pollutionPrevention_iff (c : FactStatus) (p : Art12PreventionFacts) :
    (pollutionPrevention.expected c p = .established ↔
      c = .established ∧ p.withinReasonableFeasible = .established ∧
      p.usesAvailableAdvancedTech = .established ∧ p.takesNecessaryMeasures = .established ∧
      p.preventsReducesControlsHarm = .established) ∧
    (pollutionPrevention.expected c p = .negated ↔
      c = .established ∧ (p.withinReasonableFeasible = .negated ∨
      p.usesAvailableAdvancedTech = .negated ∨ p.takesNecessaryMeasures = .negated ∨
      p.preventsReducesControlsHarm = .negated)) := by
  constructor
  · change withinScope c (.all _) = .established ↔ _
    simp [scope_established_iff, FactStatus.all, FactStatus.and_eq_established_iff]
  · change withinScope c (.all _) = .negated ↔ _
    simp [scope_negated_iff, FactStatus.all, and_negated_iff]

/-- 第14条明列的需保护保全生态与生物保护对象。 -/
@[legal_model, legal_non_action] inductive Art14ProtectedTarget where
  | rareOrFragileEcosystem
  | threatenedSpeciesHabitat
  | marineBiodiversity
  | sustainableMarineResources
  deriving DecidableEq, Repr

@[legal_model] def art14Targets : LegalModel (List Art14ProtectedTarget) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_017", "2016-02-26"⟩ (.ordinary 14) "1"
    "承包者从事勘探、开发活动应当采取必要措施，保护和保全稀有或者脆弱的生态系统，以及衰竭、受威胁或者有灭绝危险的物种和其他海洋生物的生存环境，保护海洋生物多样性，维护海洋资源的可持续利用。").literalModel
    "承包者从事勘探、开发活动须采取必要措施，分别落实稀有脆弱生态系统、受威胁物种及其他海洋生物生存环境、海洋生物多样性与海洋资源可持续利用四项保护目标。"
    "仅核第14条正面生态与生物多样性保护义务；第26条未直接援引第14条。"
    [.rareOrFragileEcosystem, .threatenedSpeciesHabitat,
     .marineBiodiversity, .sustainableMarineResources]

@[legal_model] def art14TargetsMap : LegalModel.EnumerationMapping art14Targets :=
  art14Targets.mapAtoms
    [("稀有或者脆弱的生态系统", .rareOrFragileEcosystem),
     ("衰竭、受威胁或者有灭绝危险的物种和其他海洋生物的生存环境", .threatenedSpeciesHabitat),
     ("海洋生物多样性", .marineBiodiversity),
     ("海洋资源的可持续利用", .sustainableMarineResources)]

/-- 第14条：承包者从事勘探、开发活动时对四类生态与生物多样性目标的综合保护履行判定。 -/
@[legal_model] def biodiversityProtection :
    LegalModel (FactStatus → FactStatus → FactStatus → (Art14ProtectedTarget → FactStatus) → FactStatus) :=
  art14Targets.withExpected
    (fun contractor operating necessaryMeasures targetProtected =>
      withinScope (contractor.and operating)
        (necessaryMeasures.and (FactStatus.all (art14Targets.expected.map targetProtected))))
    (conclusion := "承包者从事勘探、开发活动时，必要措施及四项生态与生物多样性保护目标均须落实。")

theorem biodiversityProtection_iff (c op nm : FactStatus) (t : Art14ProtectedTarget → FactStatus) :
    (biodiversityProtection.expected c op nm t = .established ↔
      c = .established ∧ op = .established ∧ nm = .established ∧ ∀ k, t k = .established) ∧
    (biodiversityProtection.expected c op nm t = .negated ↔
      c = .established ∧ op = .established ∧ (nm = .negated ∨ ∃ k, t k = .negated)) := by
  have hmem (k : Art14ProtectedTarget) : k ∈ art14Targets.expected := by cases k <;> decide
  constructor
  · change withinScope (c.and op) (nm.and (FactStatus.all (art14Targets.expected.map t))) = .established ↔ _
    simp [scope_established_iff, FactStatus.and_eq_established_iff, all_established_iff, hmem, and_assoc]
  · change withinScope (c.and op) (nm.and (FactStatus.all (art14Targets.expected.map t))) = .negated ↔ _
    simp [scope_negated_iff, FactStatus.and_eq_established_iff, and_negated_iff, all_negated_iff, hmem, and_assoc]

/-! ## 三、第四章科学技术研究与资源调查补全（第15至17条） -/

/-- 第15条第1款：国家支持深海科研、专业人才培养、列入优先领域并鼓励产业合作研究。 -/
@[legal_model] structure Art15ResearchSupport where
  sciTechResearch : FactStatus
  talentTraining : FactStatus
  priorityListing : FactStatus
  industryCooperation : FactStatus

@[legal_model] def sciTechAndTalentSupport :
    LegalModel (FactStatus → Art15ResearchSupport → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_017", "2016-02-26"⟩ (.ordinary 15) "1"
    "国家支持深海科学技术研究和专业人才培养，将深海科学技术列入科学技术发展的优先领域，鼓励与相关产业的合作研究。").literalModel
    "国家支持深海科研与人才培养、将深海科技列入科技发展优先领域并鼓励相关产业合作研究。"
    "仅核第15条第1款四项支持措施是否齐备。"
    (fun stateActor s =>
      withinScope stateActor
        (.all [s.sciTechResearch, s.talentTraining, s.priorityListing, s.industryCooperation]))

theorem sciTechAndTalentSupport_iff (st : FactStatus) (s : Art15ResearchSupport) :
    (sciTechAndTalentSupport.expected st s = .established ↔
      st = .established ∧ s.sciTechResearch = .established ∧ s.talentTraining = .established ∧
      s.priorityListing = .established ∧ s.industryCooperation = .established) ∧
    (sciTechAndTalentSupport.expected st s = .negated ↔
      st = .established ∧ (s.sciTechResearch = .negated ∨ s.talentTraining = .negated ∨
      s.priorityListing = .negated ∨ s.industryCooperation = .negated)) := by
  constructor
  · change withinScope st (.all _) = .established ↔ _
    simp [scope_established_iff, FactStatus.all, FactStatus.and_eq_established_iff]
  · change withinScope st (.all _) = .negated ↔ _
    simp [scope_negated_iff, FactStatus.all, and_negated_iff]

/-- 第15条第2款：国家支持企业进行深海科学技术研究与技术装备研发。 -/
@[legal_model] def enterpriseRdSupport :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_017", "2016-02-26"⟩ (.ordinary 15) "2"
    "国家支持企业进行深海科学技术研究与技术装备研发。").literalModel
    "企业开展深海科学技术研究或技术装备研发的，均属国家支持范围。"
    "第15条第2款专指企业主体，科研与装备研发两类活动择一或兼有均可落入支持范围。"
    (fun isEnterprise sciTechResearch equipmentRd =>
      withinScope isEnterprise (sciTechResearch.or equipmentRd))

theorem enterpriseRdSupport_iff (ent res eqp : FactStatus) :
    (enterpriseRdSupport.expected ent res eqp = .established ↔
      ent = .established ∧ (res = .established ∨ eqp = .established)) ∧
    (enterpriseRdSupport.expected ent res eqp = .negated ↔
      ent = .established ∧ res = .negated ∧ eqp = .negated) := by
  cases ent <;> cases res <;> cases eqp <;> decide

/-- 第16条：深海公共平台建设运行、共享合作机制及专业服务与成果共享。 -/
@[legal_model] structure Art16PlatformFacts where
  construction : FactStatus
  operation : FactStatus
  sharingMechanism : FactStatus
  servicesForResearchAndSurvey : FactStatus
  exchangeCooperationAndSharing : FactStatus

@[legal_model] def publicPlatformSupport :
    LegalModel (FactStatus → Art16PlatformFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_017", "2016-02-26"⟩ (.ordinary 16) "1"
    "国家支持深海公共平台的建设和运行，建立深海公共平台共享合作机制，为深海科学技术研究、资源调查活动提供专业服务，促进深海科学技术交流、合作及成果共享。").literalModel
    "深海公共平台制度由建设、运行、共享合作机制、科研调查专业服务及交流合作成果共享五要素构成。"
    "仅刻画第16条公共平台建设与共享机制要件。"
    (fun stateActor p =>
      withinScope stateActor
        (.all [p.construction, p.operation, p.sharingMechanism,
          p.servicesForResearchAndSurvey, p.exchangeCooperationAndSharing]))

theorem publicPlatformSupport_iff (st : FactStatus) (p : Art16PlatformFacts) :
    (publicPlatformSupport.expected st p = .established ↔
      st = .established ∧ p.construction = .established ∧ p.operation = .established ∧
      p.sharingMechanism = .established ∧ p.servicesForResearchAndSurvey = .established ∧
      p.exchangeCooperationAndSharing = .established) ∧
    (publicPlatformSupport.expected st p = .negated ↔
      st = .established ∧ (p.construction = .negated ∨ p.operation = .negated ∨
      p.sharingMechanism = .negated ∨ p.servicesForResearchAndSurvey = .negated ∨
      p.exchangeCooperationAndSharing = .negated)) := by
  constructor
  · change withinScope st (.all _) = .established ↔ _
    simp [scope_established_iff, FactStatus.all, FactStatus.and_eq_established_iff]
  · change withinScope st (.all _) = .negated ↔ _
    simp [scope_negated_iff, FactStatus.all, and_negated_iff]

/-- 第17条明列的深海科学普及开放场地与设施。 -/
@[legal_model, legal_non_action] inductive Art17OpenFacility where
  | researchVessel
  | laboratory
  | exhibitionHall
  | otherVenueOrFacility
  deriving DecidableEq, Repr

@[legal_model] def art17Facilities : LegalModel (List Art17OpenFacility) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_017", "2016-02-26"⟩ (.ordinary 17) "1"
    "国家鼓励单位和个人通过开放科学考察船舶、实验室、陈列室和其他场地、设施，举办讲座或者提供咨询等多种方式，开展深海科学普及活动。").literalModel
    "单位和个人可通过开放科考船舶、实验室、陈列室及其他场地设施，举办讲座或提供咨询等多种方式开展深海科普。"
    "开放设施、举办讲座、提供咨询及其他多种方式择一即可落入鼓励范围。"
    [.researchVessel, .laboratory, .exhibitionHall, .otherVenueOrFacility]

@[legal_model] def art17FacilitiesMap : LegalModel.EnumerationMapping art17Facilities :=
  art17Facilities.mapAtoms
    [("科学考察船舶", .researchVessel),
     ("实验室", .laboratory),
     ("陈列室", .exhibitionHall),
     ("其他场地、设施", .otherVenueOrFacility)]

/-- 第17条：判定单位或个人开展的深海科普活动是否符合鼓励方式。 -/
@[legal_model] def popularScienceEncouraged :
    LegalModel (FactStatus → (Art17OpenFacility → FactStatus) → FactStatus → FactStatus → FactStatus → FactStatus) :=
  art17Facilities.withExpected
    (fun deepSeaPopularScience openedFacility lecture consultation otherWay =>
      deepSeaPopularScience.and
        ((factAny (art17Facilities.expected.map openedFacility)).or
          (lecture.or (consultation.or otherWay))))
    (conclusion := "开展深海科学普及活动且采取开放明列设施、举办讲座、提供咨询或其他合规方式之一的，受国家鼓励。")

theorem popularScienceEncouraged_iff (pop lec con oth : FactStatus) (f : Art17OpenFacility → FactStatus) :
    popularScienceEncouraged.expected pop f lec con oth = .established ↔
      pop = .established ∧
      ((∃ k, f k = .established) ∨ lec = .established ∨ con = .established ∨ oth = .established) := by
  have hmem (k : Art17OpenFacility) : k ∈ art17Facilities.expected := by cases k <;> decide
  change pop.and ((factAny (art17Facilities.expected.map f)).or (lec.or (con.or oth))) = .established ↔ _
  simp [FactStatus.and_eq_established_iff, or_established_iff, factAny_established_iff, hmem]

/-! ## 四、第五章监督检查补全（第19条） -/

/-- 第19条：国务院海洋主管部门应当对承包者勘探、开发活动进行监督检查。 -/
@[legal_model] def supervisionDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_017", "2016-02-26"⟩ (.ordinary 19) "1"
    "国务院海洋主管部门应当对承包者勘探、开发活动进行监督检查。").literalModel
    "国务院海洋主管部门对承包者的勘探、开发活动负有法定监督检查职责（区别于第21条具体检查对象的授权性列举）。"
    "仅核第19条一般监督检查职责的触发与履行。"
    (fun isOceanAuthority isContractor engagedActivity conductedSupervision =>
      withinScope (isOceanAuthority.and (isContractor.and engagedActivity)) conductedSupervision)

theorem supervisionDuty_iff (auth contr act sup : FactStatus) :
    (supervisionDuty.expected auth contr act sup = .established ↔
      auth = .established ∧ contr = .established ∧ act = .established ∧ sup = .established) ∧
    (supervisionDuty.expected auth contr act sup = .negated ↔
      auth = .established ∧ contr = .established ∧ act = .established ∧ sup = .negated) := by
  cases auth <;> cases contr <;> cases act <;> cases sup <;> decide

/-! ## 五、第七章附则（第27至29条） -/

/-- 第27条明列界定的三项法定用语。 -/
@[legal_model, legal_non_action] inductive Art27Term where
  | exploration
  | development
  | resourceSurvey
  deriving DecidableEq, Repr

@[legal_model] def art27Terms : LegalModel (List Art27Term) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_017", "2016-02-26"⟩ (.ordinary 27) "1"
    "本法下列用语的含义：\n（一）勘探，是指在深海海底区域探寻资源，分析资源，使用和测试资源采集系统和设备、加工设施及运输系统，以及对开发时应当考虑的环境、技术、经济、商业和其他有关因素的研究。\n（二）开发，是指在深海海底区域为商业目的收回并选取资源，包括建造和操作为生产和销售资源服务的采集、加工和运输系统。\n（三）资源调查，是指在深海海底区域搜寻资源，包括估计资源成分、多少和分布情况及经济价值。").literalModel
    "第27条分别界定勘探、开发与资源调查三项核心用语的构成要素。"
    "三项定义均以“在深海海底区域”为空间前提，并以“为商业目的收回并选取资源”区分开发与勘探、资源调查。"
    [.exploration, .development, .resourceSurvey]

@[legal_model] def art27TermsMap : LegalModel.EnumerationMapping art27Terms :=
  art27Terms.mapAtoms
    [("勘探，是指", .exploration),
     ("开发，是指", .development),
     ("资源调查，是指", .resourceSurvey)]

/-- 第27条第（一）项：勘探活动的四类法定特征。 -/
@[legal_model] structure ExplorationDef where
  inDeepSeabed : FactStatus
  searchingResources : FactStatus
  analyzingResources : FactStatus
  usingTestingSystems : FactStatus
  studyingDevFactors : FactStatus

/-- 第27条第（二）项：开发活动的法定特征（商业目的收回并选取资源及生产销售系统建造操作）。 -/
@[legal_model] structure DevelopmentDef where
  inDeepSeabed : FactStatus
  commercialPurpose : FactStatus
  recoveringAndSelecting : FactStatus
  buildingOperatingSystems : FactStatus

/-- 第27条第（三）项：资源调查活动的法定特征。 -/
@[legal_model] structure ResourceSurveyDef where
  inDeepSeabed : FactStatus
  searchingResources : FactStatus
  estimatingCompositionQtyDistValue : FactStatus

@[legal_model] def qualifiesAsExploration : LegalModel (ExplorationDef → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_017", "2016-02-26"⟩ (.ordinary 27) "1.1"
    "（一）勘探，是指在深海海底区域探寻资源，分析资源，使用和测试资源采集系统和设备、加工设施及运输系统，以及对开发时应当考虑的环境、技术、经济、商业和其他有关因素的研究。").literalModel
    "在深海海底区域开展探寻、分析、使用测试采集加工运输系统或研究开发相关因素任一行为，即属法定勘探活动。"
    "以深海海底区域为必要前提。"
    (fun e =>
      e.inDeepSeabed.and
        (factAny [e.searchingResources, e.analyzingResources,
          e.usingTestingSystems, e.studyingDevFactors]))

@[legal_model] def qualifiesAsDevelopment : LegalModel (DevelopmentDef → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_017", "2016-02-26"⟩ (.ordinary 27) "1.2"
    "（二）开发，是指在深海海底区域为商业目的收回并选取资源，包括建造和操作为生产和销售资源服务的采集、加工和运输系统。").literalModel
    "在深海海底区域为商业目的收回并选取资源（含建造和操作为生产销售服务的采集、加工和运输系统）方属法定开发活动。"
    "非商业目的活动不构成法定开发。"
    (fun d =>
      d.inDeepSeabed.and
        ((d.commercialPurpose.and d.recoveringAndSelecting).or d.buildingOperatingSystems))

@[legal_model] def qualifiesAsResourceSurvey : LegalModel (ResourceSurveyDef → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_017", "2016-02-26"⟩ (.ordinary 27) "1.3"
    "（三）资源调查，是指在深海海底区域搜寻资源，包括估计资源成分、多少和分布情况及经济价值。").literalModel
    "在深海海底区域搜寻资源（包括估计资源成分、多少、分布及经济价值）构成法定资源调查。"
    "不要求商业目的或资源收回。"
    (fun s => s.inDeepSeabed.and (s.searchingResources.or s.estimatingCompositionQtyDistValue))

theorem qualifiesAsExploration_iff (e : ExplorationDef) :
    qualifiesAsExploration.expected e = .established ↔
      e.inDeepSeabed = .established ∧
      (e.searchingResources = .established ∨ e.analyzingResources = .established ∨
       e.usingTestingSystems = .established ∨ e.studyingDevFactors = .established) := by
  change e.inDeepSeabed.and (factAny _) = .established ↔ _
  simp [factAny, FactStatus.and_eq_established_iff, or_established_iff]

theorem qualifiesAsDevelopment_iff (d : DevelopmentDef) :
    qualifiesAsDevelopment.expected d = .established ↔
      d.inDeepSeabed = .established ∧
      ((d.commercialPurpose = .established ∧ d.recoveringAndSelecting = .established) ∨
       d.buildingOperatingSystems = .established) := by
  change d.inDeepSeabed.and ((d.commercialPurpose.and d.recoveringAndSelecting).or d.buildingOperatingSystems) = .established ↔ _
  simp [FactStatus.and_eq_established_iff, or_established_iff]

theorem qualifiesAsResourceSurvey_iff (s : ResourceSurveyDef) :
    qualifiesAsResourceSurvey.expected s = .established ↔
      s.inDeepSeabed = .established ∧
      (s.searchingResources = .established ∨ s.estimatingCompositionQtyDistValue = .established) := by
  change s.inDeepSeabed.and (s.searchingResources.or s.estimatingCompositionQtyDistValue) = .established ↔ _
  simp [FactStatus.and_eq_established_iff, or_established_iff]

/-- 第27条非商业目的边界定理：不具备商业目的且未建造操作生产销售系统时，即便在深海回收样品也不构成法定“开发”，但可构成“资源调查”。 -/
theorem non_commercial_survey_not_development :
    qualifiesAsDevelopment.expected ⟨.established, .negated, .established, .negated⟩ = .negated ∧
    qualifiesAsResourceSurvey.expected ⟨.established, .established, .established⟩ = .established := by
  decide

/-- 第28条：深海海底区域资源开发活动涉税事项，依照中华人民共和国税收法律、行政法规的规定执行。 -/
@[legal_model] def developmentTaxRule :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_017", "2016-02-26"⟩ (.ordinary 28) "1"
    "深海海底区域资源开发活动涉税事项，依照中华人民共和国税收法律、行政法规的规定执行。").literalModel
    "深海海底区域资源开发活动的涉税事项依照我国税收法律、行政法规执行；本条限定于“开发活动”而非单纯勘探或资源调查。"
    "仅刻画第28条涉税转致范围边界，具体税种与税率由实体税法确定。"
    (fun isDevelopmentActivity taxMatter compliesWithPrcTaxLaw =>
      withinScope (isDevelopmentActivity.and taxMatter) compliesWithPrcTaxLaw)

theorem developmentTaxRule_iff (dev tax law : FactStatus) :
    (developmentTaxRule.expected dev tax law = .established ↔
      dev = .established ∧ tax = .established ∧ law = .established) ∧
    (developmentTaxRule.expected dev tax law = .negated ↔
      dev = .established ∧ tax = .established ∧ law = .negated) := by
  cases dev <;> cases tax <;> cases law <;> decide

/-- 第28条范围边界：单纯非商业资源调查（非开发活动）不触发第28条开发涉税转致规则。 -/
theorem art28_non_development_out_of_scope (tax law : FactStatus) :
    developmentTaxRule.expected .negated tax law = .undetermined := by
  rfl

/-- 第29条：本法自2016年5月1日起施行（基于 `TimePeriod.Ymd` 的精确公历失败关闭模型）。 -/
@[legal_model] def effectiveDate : Ymd := ⟨2016, 5, 1⟩

@[legal_model] def inForceOn (queryDate : Ymd) : FactStatus :=
  if !queryDate.valid then .undetermined
  else if effectiveDate.le queryDate then .established
  else .negated

@[legal_model] def commencementModel : LegalModel (Ymd → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_017", "2016-02-26"⟩ (.ordinary 29) "1"
    "本法自2016年5月1日起施行。").literalModel
    "本法自2016年5月1日（含当日）起施行；合法查询日期早于施行日为未施行，非法公历日期失败关闭返回未决。"
    "仅刻画第29条整法施行时间边界，不替代个案溯及力或过渡适用判断。"
    inForceOn
    (assumptions := ["“自2016年5月1日起”包含2016年5月1日当日，采用 TimePeriod.Ymd.le 精确公历序比较。"])
    (externalFacts := ["待查询的公历年月日。"])

theorem art29_commencement_boundary (q : Ymd) :
    (q.valid = true →
      (commencementModel.expected q = .established ↔ effectiveDate.le q = true) ∧
      (commencementModel.expected q = .negated ↔ effectiveDate.le q = false)) ∧
    (q.valid = false → commencementModel.expected q = .undetermined) := by
  constructor
  · intro hq
    change (inForceOn q = .established ↔ _) ∧ (inForceOn q = .negated ↔ _)
    unfold inForceOn
    simp only [hq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hle : effectiveDate.le q <;> simp
  · intro hinv
    change inForceOn q = .undetermined
    unfold inForceOn
    simp [hinv]

/-- 第29条施行边界实证：通过日（2016-02-26）与施行前日（2016-04-30）均未施行，2016-05-01 当日已施行，非法日期失败关闭返回未决。 -/
theorem art29_exact_dates :
    commencementModel.expected ⟨2016, 2, 26⟩ = .negated ∧
    commencementModel.expected ⟨2016, 4, 30⟩ = .negated ∧
    commencementModel.expected ⟨2016, 5, 1⟩ = .established ∧
    commencementModel.expected ⟨2016, 2, 30⟩ = .undetermined := by
  decide

/-! ## 六、逐条机器核验投影（第1至6、12、14至17、19、27至29条，共 22 条规范记录） -/

/-- 本模块覆盖的 22 条规范分句标识。 -/
@[legal_model, legal_non_action] inductive GeneralResearchNormClause where
  | art1p1Purpose
  | art2p1Applicability
  | art2p2SeabedAreaDef
  | art3p1Principles
  | art3p2RightsProtection
  | art4p1StatePlanning
  | art5p1OceanAuthority
  | art5p1OtherDepartments
  | art6p1IntlCooperation
  | art12p1PollutionPrevention
  | art14p1BiodiversityProtection
  | art15p1ResearchAndTalent
  | art15p2EnterpriseRd
  | art16p1PublicPlatform
  | art17p1PopularScience
  | art19p1SupervisionDuty
  | art27p1Intro
  | art27p1ExplorationDef
  | art27p1DevelopmentDef
  | art27p1SurveyDef
  | art28p1TaxReferral
  | art29p1EffectiveDate
  deriving DecidableEq, Repr

@[legal_model] def art1p1NormModel : LegalModel (List GeneralResearchNormClause) :=
  art1Objectives.reading.source.literalModel
    "制定本法以规范深海勘探开发、推进科研调查、保护海洋环境、促进可持续利用并维护人类共同利益。"
    "仅核对第1条第1款。"
    [.art1p1Purpose]

@[legal_model] def art1p1NormMap : LegalModel.EnumerationMapping art1p1NormModel :=
  art1p1NormModel.mapSingleExplicit
    "为了规范深海海底区域资源勘探、开发活动，推进深海科学技术研究、资源调查，保护海洋环境，促进深海海底区域资源可持续利用，维护人类共同利益，制定本法。"
    [.art1p1Purpose]

@[norm_projection] def art1p1NormProjection : LegalModel.EnumerationProjection art1p1NormModel :=
  art1p1NormMap.statement .purpose "国家"
    (decode := art1p1NormMap.decodeExact
      "制定本法以规范深海海底区域资源勘探、开发活动，推进深海科学技术研究、资源调查，保护海洋环境，促进深海海底区域资源可持续利用，维护人类共同利益"
      "为了规范深海海底区域资源勘探、开发活动，推进深海科学技术研究、资源调查，保护海洋环境，促进深海海底区域资源可持续利用，维护人类共同利益，制定本法。")

@[legal_model] def art2p1NormModel : LegalModel (List GeneralResearchNormClause) :=
  art2Subjects.reading.source.literalModel
    "中华人民共和国的公民、法人或者其他组织从事深海海底区域五类活动适用本法。"
    "仅核对第2条第1款。"
    [.art2p1Applicability]

@[legal_model] def art2p1NormMap : LegalModel.EnumerationMapping art2p1NormModel :=
  art2p1NormModel.mapSingleExplicit
    "中华人民共和国的公民、法人或者其他组织从事深海海底区域资源勘探、开发和相关环境保护、科学技术研究、资源调查活动，适用本法。"
    [.art2p1Applicability]

@[norm_projection] def art2p1NormProjection : LegalModel.EnumerationProjection art2p1NormModel :=
  art2p1NormMap.statement .purpose "中华人民共和国的公民、法人或者其他组织"
    (decode := art2p1NormMap.decodeExact
      "从事深海海底区域资源勘探、开发和相关环境保护、科学技术研究、资源调查活动，适用本法"
      "中华人民共和国的公民、法人或者其他组织从事深海海底区域资源勘探、开发和相关环境保护、科学技术研究、资源调查活动，适用本法。")
    (territorialScope := some "深海海底区域资源勘探、开发和相关环境保护、科学技术研究、资源调查活动")

@[legal_model] def art2p2NormModel : LegalModel (List GeneralResearchNormClause) :=
  art2Zones.reading.source.literalModel
    "本法所称深海海底区域是指中华人民共和国和其他国家管辖范围以外的海床、洋底及其底土。"
    "仅核对第2条第2款。"
    [.art2p2SeabedAreaDef]

@[legal_model] def art2p2NormMap : LegalModel.EnumerationMapping art2p2NormModel :=
  art2p2NormModel.mapSingleExplicit
    "本法所称深海海底区域，是指中华人民共和国和其他国家管辖范围以外的海床、洋底及其底土。"
    [.art2p2SeabedAreaDef]

@[norm_projection] def art2p2NormProjection : LegalModel.EnumerationProjection art2p2NormModel :=
  art2p2NormMap.statement .composition "本法"
    (decode := art2p2NormMap.decodeExact
      "界定深海海底区域为中华人民共和国和其他国家管辖范围以外的海床、洋底及其底土"
      "本法所称深海海底区域，是指中华人民共和国和其他国家管辖范围以外的海床、洋底及其底土。")
    (territorialScope := some "中华人民共和国和其他国家管辖范围以外的海床、洋底及其底土")

@[legal_model] def art3p1NormModel : LegalModel (List GeneralResearchNormClause) :=
  art3Principles.reading.source.literalModel
    "深海海底区域资源勘探、开发活动应当坚持和平利用、合作共享、保护环境、维护人类共同利益的原则。"
    "仅核对第3条第1款。"
    [.art3p1Principles]

@[legal_model] def art3p1NormMap : LegalModel.EnumerationMapping art3p1NormModel :=
  art3p1NormModel.mapSingleExplicit
    "深海海底区域资源勘探、开发活动应当坚持和平利用、合作共享、保护环境、维护人类共同利益的原则。"
    [.art3p1Principles]

@[norm_projection] def art3p1NormProjection : LegalModel.EnumerationProjection art3p1NormModel :=
  art3p1NormMap.statement .duty "从事深海海底区域资源勘探、开发活动的单位和个人"
    (decode := art3p1NormMap.decodeExact
      "应当坚持和平利用、合作共享、保护环境、维护人类共同利益的原则"
      "深海海底区域资源勘探、开发活动应当坚持和平利用、合作共享、保护环境、维护人类共同利益的原则。")

@[legal_model] def art3p2NormModel : LegalModel (List GeneralResearchNormClause) :=
  art3ProtectedActivities.reading.source.literalModel
    "国家保护从事深海勘探、开发和资源调查活动的中国公民、法人或者其他组织的正当权益。"
    "仅核对第3条第2款。"
    [.art3p2RightsProtection]

@[legal_model] def art3p2NormMap : LegalModel.EnumerationMapping art3p2NormModel :=
  art3p2NormModel.mapSingleExplicit
    "国家保护从事深海海底区域资源勘探、开发和资源调查活动的中华人民共和国公民、法人或者其他组织的正当权益。"
    [.art3p2RightsProtection]

@[norm_projection] def art3p2NormProjection : LegalModel.EnumerationProjection art3p2NormModel :=
  art3p2NormMap.statement .right "中华人民共和国公民、法人或者其他组织"
    (decode := art3p2NormMap.decodeExact
      "国家保护其从事深海海底区域资源勘探、开发和资源调查活动的正当权益"
      "国家保护从事深海海底区域资源勘探、开发和资源调查活动的中华人民共和国公民、法人或者其他组织的正当权益。")

@[legal_model] def art4p1NormModel : LegalModel (List GeneralResearchNormClause) :=
  statePlanningAndPolicy.reading.source.literalModel
    "国家制定规划并采取经济、技术政策和措施，鼓励科研调查，提升勘探开发和海洋环保能力。"
    "仅核对第4条第1款。"
    [.art4p1StatePlanning]

@[legal_model] def art4p1NormMap : LegalModel.EnumerationMapping art4p1NormModel :=
  art4p1NormModel.mapSingleExplicit
    "国家制定有关深海海底区域资源勘探、开发规划，并采取经济、技术政策和措施，鼓励深海科学技术研究和资源调查，提升资源勘探、开发和海洋环境保护的能力。"
    [.art4p1StatePlanning]

@[norm_projection] def art4p1NormProjection : LegalModel.EnumerationProjection art4p1NormModel :=
  art4p1NormMap.statement .duty "国家"
    (decode := art4p1NormMap.decodeExact
      "制定有关深海海底区域资源勘探、开发规划，并采取经济、技术政策和措施，鼓励深海科学技术研究和资源调查，提升资源勘探、开发和海洋环境保护的能力"
      "国家制定有关深海海底区域资源勘探、开发规划，并采取经济、技术政策和措施，鼓励深海科学技术研究和资源调查，提升资源勘探、开发和海洋环境保护的能力。")

@[legal_model] def art5p1OceanNormModel : LegalModel (List GeneralResearchNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_017", "2016-02-26"⟩ (.ordinary 5) "1"
    "国务院海洋主管部门负责对深海海底区域资源勘探、开发和资源调查活动的监督管理。").literalModel
    "国务院海洋主管部门负责对深海海底区域资源勘探、开发和资源调查活动的监督管理。"
    "仅核对第5条第1款第一句法定职权分工。"
    [.art5p1OceanAuthority]

@[legal_model] def art5p1OceanNormMap : LegalModel.EnumerationMapping art5p1OceanNormModel :=
  art5p1OceanNormModel.mapSingleExplicit
    "国务院海洋主管部门负责对深海海底区域资源勘探、开发和资源调查活动的监督管理。"
    [.art5p1OceanAuthority]

@[norm_projection] def art5p1OceanNormProjection :
    LegalModel.EnumerationProjection art5p1OceanNormModel :=
  art5p1OceanNormMap.statement .authority "国务院海洋主管部门"
    (decode := art5p1OceanNormMap.decodeExact
      "负责对深海海底区域资源勘探、开发和资源调查活动的监督管理"
      "国务院海洋主管部门负责对深海海底区域资源勘探、开发和资源调查活动的监督管理。")

@[legal_model] def art5p1OtherNormModel : LegalModel (List GeneralResearchNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_017", "2016-02-26"⟩ (.ordinary 5) "1"
    "国务院其他有关部门按照国务院规定的职责负责相关管理工作。").literalModel
    "国务院其他有关部门按照国务院规定的职责负责相关管理工作。"
    "仅核对第5条第1款第二句法定职权分工。"
    [.art5p1OtherDepartments]

@[legal_model] def art5p1OtherNormMap : LegalModel.EnumerationMapping art5p1OtherNormModel :=
  art5p1OtherNormModel.mapSingleExplicit
    "国务院其他有关部门按照国务院规定的职责负责相关管理工作。"
    [.art5p1OtherDepartments]

@[norm_projection] def art5p1OtherNormProjection :
    LegalModel.EnumerationProjection art5p1OtherNormModel :=
  art5p1OtherNormMap.statement .authority "国务院其他有关部门"
    (decode := art5p1OtherNormMap.decodeExact
      "按照国务院规定的职责负责相关管理工作"
      "国务院其他有关部门按照国务院规定的职责负责相关管理工作。")

@[legal_model] def art6p1NormModel : LegalModel (List GeneralResearchNormClause) :=
  art6CoopFields.reading.source.literalModel
    "国家鼓励和支持在深海勘探开发及相关环保、资源调查、科研和教育培训等方面开展国际合作。"
    "仅核对第6条第1款。"
    [.art6p1IntlCooperation]

@[legal_model] def art6p1NormMap : LegalModel.EnumerationMapping art6p1NormModel :=
  art6p1NormModel.mapSingleExplicit
    "国家鼓励和支持在深海海底区域资源勘探、开发和相关环境保护、资源调查、科学技术研究和教育培训等方面，开展国际合作。"
    [.art6p1IntlCooperation]

@[norm_projection] def art6p1NormProjection : LegalModel.EnumerationProjection art6p1NormModel :=
  art6p1NormMap.statement .purpose "国家"
    (decode := art6p1NormMap.decodeExact
      "鼓励和支持在深海海底区域资源勘探、开发和相关环境保护、资源调查、科学技术研究和教育培训等方面，开展国际合作"
      "国家鼓励和支持在深海海底区域资源勘探、开发和相关环境保护、资源调查、科学技术研究和教育培训等方面，开展国际合作。")

@[legal_model] def art12p1NormModel : LegalModel (List GeneralResearchNormClause) :=
  pollutionPrevention.reading.source.literalModel
    "承包者应当在合理、可行范围内利用可获得先进技术采取必要措施防治海洋环境污染和其他危害。"
    "仅核对第12条第1款。"
    [.art12p1PollutionPrevention]

@[legal_model] def art12p1NormMap : LegalModel.EnumerationMapping art12p1NormModel :=
  art12p1NormModel.mapSingleExplicit
    "承包者应当在合理、可行的范围内，利用可获得的先进技术，采取必要措施，防止、减少、控制勘探、开发区域内的活动对海洋环境造成的污染和其他危害。"
    [.art12p1PollutionPrevention]

@[norm_projection] def art12p1NormProjection : LegalModel.EnumerationProjection art12p1NormModel :=
  art12p1NormMap.statement .duty "承包者"
    (decode := art12p1NormMap.decodeExact
      "应当在合理、可行的范围内，利用可获得的先进技术，采取必要措施，防止、减少、控制勘探、开发区域内的活动对海洋环境造成的污染和其他危害"
      "承包者应当在合理、可行的范围内，利用可获得的先进技术，采取必要措施，防止、减少、控制勘探、开发区域内的活动对海洋环境造成的污染和其他危害。")

@[legal_model] def art14p1NormModel : LegalModel (List GeneralResearchNormClause) :=
  art14Targets.reading.source.literalModel
    "承包者从事勘探、开发活动应当采取必要措施保护稀有脆弱生态系统、受威胁物种生存环境与海洋生物多样性。"
    "仅核对第14条第1款。"
    [.art14p1BiodiversityProtection]

@[legal_model] def art14p1NormMap : LegalModel.EnumerationMapping art14p1NormModel :=
  art14p1NormModel.mapSingleExplicit
    "承包者从事勘探、开发活动应当采取必要措施，保护和保全稀有或者脆弱的生态系统，以及衰竭、受威胁或者有灭绝危险的物种和其他海洋生物的生存环境，保护海洋生物多样性，维护海洋资源的可持续利用。"
    [.art14p1BiodiversityProtection]

@[norm_projection] def art14p1NormProjection : LegalModel.EnumerationProjection art14p1NormModel :=
  art14p1NormMap.statement .duty "承包者"
    (decode := art14p1NormMap.decodeExact
      "采取必要措施，保护和保全稀有或者脆弱的生态系统，以及衰竭、受威胁或者有灭绝危险的物种和其他海洋生物的生存环境，保护海洋生物多样性，维护海洋资源的可持续利用"
      "承包者从事勘探、开发活动应当采取必要措施，保护和保全稀有或者脆弱的生态系统，以及衰竭、受威胁或者有灭绝危险的物种和其他海洋生物的生存环境，保护海洋生物多样性，维护海洋资源的可持续利用。")
    (prerequisites := ["从事勘探、开发活动"])

@[legal_model] def art15p1NormModel : LegalModel (List GeneralResearchNormClause) :=
  sciTechAndTalentSupport.reading.source.literalModel
    "国家支持深海科研与人才培养，将深海科技列入优先领域并鼓励相关产业合作研究。"
    "仅核对第15条第1款。"
    [.art15p1ResearchAndTalent]

@[legal_model] def art15p1NormMap : LegalModel.EnumerationMapping art15p1NormModel :=
  art15p1NormModel.mapSingleExplicit
    "国家支持深海科学技术研究和专业人才培养，将深海科学技术列入科学技术发展的优先领域，鼓励与相关产业的合作研究。"
    [.art15p1ResearchAndTalent]

@[norm_projection] def art15p1NormProjection : LegalModel.EnumerationProjection art15p1NormModel :=
  art15p1NormMap.statement .purpose "国家"
    (decode := art15p1NormMap.decodeExact
      "支持深海科学技术研究和专业人才培养，将深海科学技术列入科学技术发展的优先领域，鼓励与相关产业的合作研究"
      "国家支持深海科学技术研究和专业人才培养，将深海科学技术列入科学技术发展的优先领域，鼓励与相关产业的合作研究。")

@[legal_model] def art15p2NormModel : LegalModel (List GeneralResearchNormClause) :=
  enterpriseRdSupport.reading.source.literalModel
    "国家支持企业进行深海科学技术研究与技术装备研发。"
    "仅核对第15条第2款。"
    [.art15p2EnterpriseRd]

@[legal_model] def art15p2NormMap : LegalModel.EnumerationMapping art15p2NormModel :=
  art15p2NormModel.mapSingleExplicit
    "国家支持企业进行深海科学技术研究与技术装备研发。"
    [.art15p2EnterpriseRd]

@[norm_projection] def art15p2NormProjection : LegalModel.EnumerationProjection art15p2NormModel :=
  art15p2NormMap.statement .purpose "国家"
    (decode := art15p2NormMap.decodeExact
      "支持企业进行深海科学技术研究与技术装备研发"
      "国家支持企业进行深海科学技术研究与技术装备研发。")

@[legal_model] def art16p1NormModel : LegalModel (List GeneralResearchNormClause) :=
  publicPlatformSupport.reading.source.literalModel
    "国家支持深海公共平台建设运行与共享合作机制，为科研和调查提供专业服务并促进成果共享。"
    "仅核对第16条第1款。"
    [.art16p1PublicPlatform]

@[legal_model] def art16p1NormMap : LegalModel.EnumerationMapping art16p1NormModel :=
  art16p1NormModel.mapSingleExplicit
    "国家支持深海公共平台的建设和运行，建立深海公共平台共享合作机制，为深海科学技术研究、资源调查活动提供专业服务，促进深海科学技术交流、合作及成果共享。"
    [.art16p1PublicPlatform]

@[norm_projection] def art16p1NormProjection : LegalModel.EnumerationProjection art16p1NormModel :=
  art16p1NormMap.statement .purpose "国家"
    (decode := art16p1NormMap.decodeExact
      "支持深海公共平台的建设和运行，建立深海公共平台共享合作机制，为深海科学技术研究、资源调查活动提供专业服务，促进深海科学技术交流、合作及成果共享"
      "国家支持深海公共平台的建设和运行，建立深海公共平台共享合作机制，为深海科学技术研究、资源调查活动提供专业服务，促进深海科学技术交流、合作及成果共享。")

@[legal_model] def art17p1NormModel : LegalModel (List GeneralResearchNormClause) :=
  art17Facilities.reading.source.literalModel
    "国家鼓励单位和个人通过开放场地设施、举办讲座或提供咨询等多种方式开展深海科学普及活动。"
    "仅核对第17条第1款。"
    [.art17p1PopularScience]

@[legal_model] def art17p1NormMap : LegalModel.EnumerationMapping art17p1NormModel :=
  art17p1NormModel.mapSingleExplicit
    "国家鼓励单位和个人通过开放科学考察船舶、实验室、陈列室和其他场地、设施，举办讲座或者提供咨询等多种方式，开展深海科学普及活动。"
    [.art17p1PopularScience]

@[norm_projection] def art17p1NormProjection : LegalModel.EnumerationProjection art17p1NormModel :=
  art17p1NormMap.statement .purpose "国家"
    (decode := art17p1NormMap.decodeExact
      "鼓励单位和个人通过开放科学考察船舶、实验室、陈列室和其他场地、设施，举办讲座或者提供咨询等多种方式，开展深海科学普及活动"
      "国家鼓励单位和个人通过开放科学考察船舶、实验室、陈列室和其他场地、设施，举办讲座或者提供咨询等多种方式，开展深海科学普及活动。")

@[legal_model] def art19p1NormModel : LegalModel (List GeneralResearchNormClause) :=
  supervisionDuty.reading.source.literalModel
    "国务院海洋主管部门应当对承包者勘探、开发活动进行监督检查。"
    "仅核对第19条第1款。"
    [.art19p1SupervisionDuty]

@[legal_model] def art19p1NormMap : LegalModel.EnumerationMapping art19p1NormModel :=
  art19p1NormModel.mapSingleExplicit
    "国务院海洋主管部门应当对承包者勘探、开发活动进行监督检查。"
    [.art19p1SupervisionDuty]

@[norm_projection] def art19p1NormProjection : LegalModel.EnumerationProjection art19p1NormModel :=
  art19p1NormMap.statement .duty "国务院海洋主管部门"
    (decode := art19p1NormMap.decodeExact
      "对承包者勘探、开发活动进行监督检查"
      "国务院海洋主管部门应当对承包者勘探、开发活动进行监督检查。")

@[legal_model] def art27p1IntroNormModel : LegalModel (List GeneralResearchNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_017", "2016-02-26"⟩ (.ordinary 27) "1"
    "本法下列用语的含义：").literalModel
    "第27条统领句引出勘探、开发、资源调查三项法定用语含义。"
    "仅核对第27条第1款统领句记录。"
    [.art27p1Intro]

@[legal_model] def art27p1IntroNormMap : LegalModel.EnumerationMapping art27p1IntroNormModel :=
  art27p1IntroNormModel.mapSingleExplicit "本法下列用语的含义：" [.art27p1Intro]

@[norm_projection] def art27p1IntroNormProjection :
    LegalModel.EnumerationProjection art27p1IntroNormModel :=
  art27p1IntroNormMap.statement .composition "本法"
    (decode := art27p1IntroNormMap.decodeExact
      "界定勘探、开发、资源调查用语含义"
      "本法下列用语的含义：")
    (territorialScope := some "深海海底区域资源勘探开发")

@[legal_model] def art27p1ExplNormModel : LegalModel (List GeneralResearchNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_017", "2016-02-26"⟩ (.ordinary 27) "1"
    "勘探，是指在深海海底区域探寻资源，分析资源，使用和测试资源采集系统和设备、加工设施及运输系统，以及对开发时应当考虑的环境、技术、经济、商业和其他有关因素的研究。").literalModel
    "界定深海海底区域资源勘探的法定含义。"
    "仅核对第27条第1款第（一）项勘探定义记录。"
    [.art27p1ExplorationDef]

@[legal_model] def art27p1ExplNormMap : LegalModel.EnumerationMapping art27p1ExplNormModel :=
  art27p1ExplNormModel.mapSingleExplicit
    "勘探，是指在深海海底区域探寻资源，分析资源，使用和测试资源采集系统和设备、加工设施及运输系统，以及对开发时应当考虑的环境、技术、经济、商业和其他有关因素的研究。"
    [.art27p1ExplorationDef]

@[norm_projection] def art27p1ExplNormProjection :
    LegalModel.EnumerationProjection art27p1ExplNormModel :=
  art27p1ExplNormMap.statement .composition "勘探"
    (decode := art27p1ExplNormMap.decodeExact
      "指在深海海底区域探寻资源，分析资源，使用和测试资源采集系统和设备、加工设施及运输系统，以及对开发时应当考虑的环境、技术、经济、商业和其他有关因素的研究"
      "勘探，是指在深海海底区域探寻资源，分析资源，使用和测试资源采集系统和设备、加工设施及运输系统，以及对开发时应当考虑的环境、技术、经济、商业和其他有关因素的研究。")
    (territorialScope := some "深海海底区域")

@[legal_model] def art27p1DevNormModel : LegalModel (List GeneralResearchNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_017", "2016-02-26"⟩ (.ordinary 27) "1"
    "开发，是指在深海海底区域为商业目的收回并选取资源，包括建造和操作为生产和销售资源服务的采集、加工和运输系统。").literalModel
    "界定深海海底区域资源开发的法定含义。"
    "仅核对第27条第1款第（二）项开发定义记录。"
    [.art27p1DevelopmentDef]

@[legal_model] def art27p1DevNormMap : LegalModel.EnumerationMapping art27p1DevNormModel :=
  art27p1DevNormModel.mapSingleExplicit
    "开发，是指在深海海底区域为商业目的收回并选取资源，包括建造和操作为生产和销售资源服务的采集、加工和运输系统。"
    [.art27p1DevelopmentDef]

@[norm_projection] def art27p1DevNormProjection :
    LegalModel.EnumerationProjection art27p1DevNormModel :=
  art27p1DevNormMap.statement .composition "开发"
    (decode := art27p1DevNormMap.decodeExact
      "指在深海海底区域为商业目的收回并选取资源，包括建造和操作为生产和销售资源服务的采集、加工和运输系统"
      "开发，是指在深海海底区域为商业目的收回并选取资源，包括建造和操作为生产和销售资源服务的采集、加工和运输系统。")
    (territorialScope := some "深海海底区域")

@[legal_model] def art27p1SurveyNormModel : LegalModel (List GeneralResearchNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_017", "2016-02-26"⟩ (.ordinary 27) "1"
    "资源调查，是指在深海海底区域搜寻资源，包括估计资源成分、多少和分布情况及经济价值。").literalModel
    "界定深海海底区域资源调查的法定含义。"
    "仅核对第27条第1款第（三）项资源调查定义记录。"
    [.art27p1SurveyDef]

@[legal_model] def art27p1SurveyNormMap : LegalModel.EnumerationMapping art27p1SurveyNormModel :=
  art27p1SurveyNormModel.mapSingleExplicit
    "资源调查，是指在深海海底区域搜寻资源，包括估计资源成分、多少和分布情况及经济价值。"
    [.art27p1SurveyDef]

@[norm_projection] def art27p1SurveyNormProjection :
    LegalModel.EnumerationProjection art27p1SurveyNormModel :=
  art27p1SurveyNormMap.statement .composition "资源调查"
    (decode := art27p1SurveyNormMap.decodeExact
      "指在深海海底区域搜寻资源，包括估计资源成分、多少和分布情况及经济价值"
      "资源调查，是指在深海海底区域搜寻资源，包括估计资源成分、多少和分布情况及经济价值。")
    (territorialScope := some "深海海底区域")

@[legal_model] def art28p1NormModel : LegalModel (List GeneralResearchNormClause) :=
  developmentTaxRule.reading.source.literalModel
    "深海海底区域资源开发活动涉税事项依照中华人民共和国税收法律、行政法规的规定执行。"
    "仅核对第28条第1款。"
    [.art28p1TaxReferral]

@[legal_model] def art28p1NormMap : LegalModel.EnumerationMapping art28p1NormModel :=
  art28p1NormModel.mapSingleExplicit
    "深海海底区域资源开发活动涉税事项，依照中华人民共和国税收法律、行政法规的规定执行。"
    [.art28p1TaxReferral]

@[norm_projection] def art28p1NormProjection : LegalModel.EnumerationProjection art28p1NormModel :=
  art28p1NormMap.statement .other "深海海底区域资源开发活动涉税事项的纳税人"
    (decode := art28p1NormMap.decodeExact
      "涉税事项依照中华人民共和国税收法律、行政法规的规定执行"
      "深海海底区域资源开发活动涉税事项，依照中华人民共和国税收法律、行政法规的规定执行。")
    (prerequisites := ["从事深海海底区域资源开发活动"])
    (territorialScope := some "中华人民共和国税收法律、行政法规")

@[legal_model] def art29p1NormModel : LegalModel (List GeneralResearchNormClause) :=
  commencementModel.reading.source.literalModel
    "本法自2016年5月1日起施行。"
    "仅核对第29条第1款施行效力规范。"
    [.art29p1EffectiveDate]

@[legal_model] def art29p1NormMap : LegalModel.EnumerationMapping art29p1NormModel :=
  art29p1NormModel.mapSingleExplicit "本法自2016年5月1日起施行。" [.art29p1EffectiveDate]

@[norm_projection] def art29p1NormProjection : LegalModel.EnumerationProjection art29p1NormModel :=
  art29p1NormMap.statement .effect "本法"
    (decode := art29p1NormMap.decodeExact
      "自2016年5月1日起施行"
      "本法自2016年5月1日起施行。")
    (proceduralTiming := some "2016年5月1日")

end CnLaw.Semantics.DeepSeabed.GeneralAndResearch
