import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.StateInstitutions.IndependentPowers

/-!
# 《中华人民共和国香港特别行政区驻军法》总则、防务职责、特区关系、义务纪律与附则（第 1–6、8–19、28–30 条）

- **正式法名**：《中华人民共和国香港特别行政区驻军法》（全国目录编号 `cn_02_030`）。
- **版本与施行**：1996 年 12 月 30 日第八届全国人民代表大会常务委员会第二十三次会议通过，中华人民共和国主席令第八十号公布，依第 30 条自 `1997-07-01` 起施行。
- **已建模条款**：第 1–6 条、第 8–19 条、第 28–30 条（与既有模块
  `CnLaw.Semantics.Constitutional.HongKongGarrison.Jurisdiction` 的第 7、20–27 条合并构成全法 30/30 条号登记）。
- **阅读导航**：
  1. 总则（第 1–4 条）：立法宗旨与双法依据、三军组成与名称、中央军委领导/员额确定与人员轮换制度、中央人民政府负担费用；
  2. 防务职责（第 5–6、8 条）：四项明列防务职责、战争/紧急状态适用全国性法律的职责转换、依法制止妨碍执行职务行为的权限；
  3. 驻军与特区政府关系（第 9–15 条）：不干预地方事务、特区支持保障与涉驻军政策法案征求意见、涉及公共利益的军事活动事先通报、军事设施保护与军事禁区五层规则、军事用地无偿移交与公共用途换地费用对比、协助维持社会治安与救助灾害三级批准指挥链、必要联系协商机制；
  4. 驻军人员义务与纪律（第 16–19 条）：五项明列义务、禁止参加香港政治/宗教/社会组织、营利活动与军人职责不相称活动的非对称禁令、违法法律责任与违纪纪律处分双轨追究；
  5. 附则（第 28–30 条）：司法联系与相互协助、全国人大常委会专属解释权、1997 年 7 月 1 日公历施行边界（采用 `CnLaw.TimePeriod.Ymd` 精确校验）。
- **共用计算口径与模型边界**：
  - 事实前提统一采用三值 `CnLaw.Organization.FactStatus`（`established` / `negated` / `undetermined`），未查明事实保持未定，不塌缩为否定；
  - 施行日期校验采用 `CnLaw.TimePeriod.Ymd` 精确公历日期（非法公历日 fail-closed 返回 `none`）；
  - 本模块限定作用域于《香港特别行政区驻军法》（`cn_02_030`），不与《澳门特别行政区驻军法》（`cn_02_034`）混用类型或条款。
-/

namespace CnLaw.Semantics.Constitutional.HongKongGarrison.DutiesAndRelations

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.LegalModel CnLaw.TimePeriod

/-! ## 第一章：总则（第 1–4 条） -/

/-- 第 1 条明列的立法双法依据。 -/
@[legal_model, legal_non_action] inductive StatutoryBasis where
  | constitution
  | hkBasicLaw
  deriving DecidableEq, Repr

@[legal_model] def art1BasisListModel : LegalModel (List StatutoryBasis) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 1, "1"⟩
    "为了保障中央人民政府派驻香港特别行政区负责防务的军队依法履行职责，维护国家的主权、统一、领土完整和香港的安全，根据宪法和香港特别行政区基本法，制定本法。").literalModel
    "第 1 条明确本法根据宪法和香港特别行政区基本法制定，以保障香港驻军依法履行防务职责并维护国家主权、统一、领土完整和香港安全。"
    "仅刻画第 1 条立法宗旨与双法依据结构，不替代基本法第 14 条等实体规范的另行审查。"
    [.constitution, .hkBasicLaw]

@[legal_model] def art1BasisListMapping : EnumerationMapping art1BasisListModel :=
  art1BasisListModel.mapAtoms [("宪法", .constitution), ("香港特别行政区基本法", .hkBasicLaw)]

/-- 第 1 条双法依据与宗旨核验。 -/
@[legal_model] def art1PurposeSatisfied (constitutionGrounded basicLawGrounded defensePurpose : FactStatus) :
    FactStatus :=
  FactStatus.all [constitutionGrounded, basicLawGrounded, defensePurpose]

@[legal_model] def art1PurposeBinding : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  art1BasisListModel.withExpected art1PurposeSatisfied
    "第 1 条要求同时具备宪法依据、香港特别行政区基本法依据以及保障防务职责与国家/香港安全之目的。"
    "仅用于条文宗旨对齐核验。"

@[legal_auxiliary "纯三值强 Kleene 逻辑 FactStatus.all 否定充要辅助引理"]
private theorem factStatus_all_eq_negated_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by simp [FactStatus.all]
  | x :: xs => by
    have ih := factStatus_all_eq_negated_iff xs
    cases x <;> cases h : FactStatus.all xs <;> simp [FactStatus.all, FactStatus.and, h]
    all_goals first
      | exact fun hm => by have := ih.mpr ⟨.negated, hm, rfl⟩; simp [h] at this
      | exact by obtain ⟨y, hy, rfl⟩ := ih.mp h; exact hy

theorem art1_purpose_satisfied_iff (c b d : FactStatus) :
    (art1PurposeSatisfied c b d = .established ↔
      c = .established ∧ b = .established ∧ d = .established) ∧
    (art1PurposeSatisfied c b d = .negated ↔
      c = .negated ∨ b = .negated ∨ d = .negated) := by
  cases c <;> cases b <;> cases d <;> decide

/-- 第 2 条明列的香港驻军三军组成（与《澳门特别行政区驻军法》第 2 条不列固定军种不同）。 -/
@[legal_model, legal_non_action] inductive ServiceBranch where
  | army
  | navy
  | airForce
  deriving DecidableEq, Repr

@[legal_model] def art2BranchesModel : LegalModel (List ServiceBranch) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 2, "1"⟩
    "中央人民政府派驻香港特别行政区负责防务的军队，由中国人民解放军陆军、海军、空军部队组成，称中国人民解放军驻香港部队（以下称香港驻军）。").literalModel
    "第 2 条明确香港驻军由中国人民解放军陆军、海军、空军部队组成，正式名称为中国人民解放军驻香港部队。"
    "仅刻画第 2 条法定三军组成，不限定各军种内部编制比例。"
    [.army, .navy, .airForce]

@[legal_model] def art2BranchesMapping : EnumerationMapping art2BranchesModel :=
  art2BranchesModel.mapAtoms [("陆军", .army), ("海军", .navy), ("空军", .airForce)]

/-- 第 2 条：验证拟纳入香港驻军的部队是否属于法定三军组成且由中央人民政府派驻负责香港防务。 -/
@[legal_model] def art2ValidGarrisonComponent (dispatchedByCpg : FactStatus) (branch : ServiceBranch) :
    FactStatus :=
  FactStatus.and dispatchedByCpg (FactStatus.ofBool (art2BranchesModel.expected.contains branch))

@[legal_model] def art2ComponentBinding : LegalModel (FactStatus → ServiceBranch → FactStatus) :=
  art2BranchesModel.withExpected art2ValidGarrisonComponent
    "香港驻军须由中央人民政府派驻，由人民解放军陆军、海军、空军部队组成。"
    "不涵盖未经中央人民政府派驻负责香港防务的其他武装力量。"

theorem art2_all_three_branches_covered (s : FactStatus) (b : ServiceBranch) :
    b ∈ art2BranchesModel.expected ∧ art2ValidGarrisonComponent s b = s := by
  cases s <;> cases b <;> decide

/-- 第 3 条：中央军委领导、依防务需要确定员额与人员轮换制度。 -/
@[legal_model] structure Art3CommandFacts where
  ledByCmc : FactStatus
  sizeSetByHkDefenseNeeds : FactStatus
  implementsRotationSystem : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3CommandCompliant (f : Art3CommandFacts) : FactStatus :=
  FactStatus.all [f.ledByCmc, f.sizeSetByHkDefenseNeeds, f.implementsRotationSystem]

@[legal_model] def art3Binding : LegalModel (Art3CommandFacts → FactStatus) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 3, "1"⟩
    "香港驻军由中华人民共和国中央军事委员会领导，其员额根据香港特别行政区防务的需要确定。").literalModel
    "香港驻军须受中央军委领导、员额依据香港特区防务需要确定，并依第 3 条第 2 款实行人员轮换制度。"
    "具体员额数字与轮换周期属于军事与防务决定，须从外部核定。"
    art3CommandCompliant
    (methods := [.literal, .systematic])
    (supporting :=
      [⟨SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 3, "2"⟩ "香港驻军实行人员轮换制度。", .relatedProvision, "第 3 条第 2 款确立人员轮换制度。"⟩])
    (externalFacts := ["是否由中央军委领导、员额是否依防务需要确定、是否实行人员轮换制度。"])

theorem art3_command_compliant_iff (f : Art3CommandFacts) :
    (art3CommandCompliant f = .established ↔
      f.ledByCmc = .established ∧
      f.sizeSetByHkDefenseNeeds = .established ∧
      f.implementsRotationSystem = .established) ∧
    (art3CommandCompliant f = .negated ↔
      f.ledByCmc = .negated ∨
      f.sizeSetByHkDefenseNeeds = .negated ∨
      f.implementsRotationSystem = .negated) := by
  rcases f with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

/-- 第 4 条与第 13 条第 2 款共同区分的费用负担主体。 -/
@[legal_model, legal_non_action] inductive CostBearer where
  | centralPeoplesGovernment
  | hksarGovernment
  deriving DecidableEq, Repr

@[legal_model] def art4CostBearerModel : LegalModel (List CostBearer) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 4, "1"⟩ "香港驻军费用由中央人民政府负担。").literalModel
    "第 4 条规定香港驻军的常规费用全部由中央人民政府负担（与第 13 条第 2 款特区政府因公共用途换地负担全部费用形成对照）。"
    "仅规范驻军常规费用负担主体，不涵盖第 13 条第 2 款公共用途换地重建费用。"
    [.centralPeoplesGovernment]

@[legal_model] def art4CostBearerMapping : EnumerationMapping art4CostBearerModel :=
  art4CostBearerModel.mapAtoms [("中央人民政府", .centralPeoplesGovernment)]

@[legal_model, legal_organization_use] def art4CostBearerOrgRefs :
    OrganizationReferences art4CostBearerMapping :=
  art4CostBearerMapping.uniformOrgId CnLaw.Semantics.OrganizationAuthority.stateCouncilIdentity.expected

/-- 第 4 条：香港驻军常规费用负担主体判定。 -/
@[legal_model] def art4RegularExpenseBearer (isRegularGarrisonExpense : FactStatus) : Option CostBearer :=
  match isRegularGarrisonExpense with
  | .established => some .centralPeoplesGovernment
  | .negated | .undetermined => none

@[legal_model] def art4ExpenseBinding : LegalModel (FactStatus → Option CostBearer) :=
  art4CostBearerModel.withExpected art4RegularExpenseBearer
    "确属香港驻军常规费用的，一律由中央人民政府负担；属性未决时 fail-closed 返回 none。"
    "香港特区政府不承担第 4 条项下的常规驻军费用。"

theorem art4_regular_expense_central_only (s : FactStatus) :
    (art4RegularExpenseBearer s = some .centralPeoplesGovernment ↔ s = .established) ∧
    (art4RegularExpenseBearer s = none ↔ s ≠ .established) := by
  cases s <;> decide

theorem art4_hksar_never_bears_regular_expense (s : FactStatus) :
    art4RegularExpenseBearer s ≠ some .hksarGovernment := by
  cases s <;> decide

/-! ## 第二章：香港驻军的职责（第 5–6、8 条） -/

/-- 第 5 条明列的四项防务职责。 -/
@[legal_model, legal_non_action] inductive DefenseDuty where
  | preventAndResistAggression
  | performDefenseGuardDuty
  | manageMilitaryFacilities
  | handleForeignMilitaryMatters
  deriving DecidableEq, Repr

@[legal_model] def art5DefenseDutiesModel : LegalModel (List DefenseDuty) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 5, "1"⟩
    "香港驻军履行下列防务职责：\n（一）防备和抵抗侵略，保卫香港特别行政区的安全；\n（二）担负防卫勤务；\n（三）管理军事设施；\n（四）承办有关的涉外军事事宜。").literalModel
    "第 5 条以四项封闭式列举规定香港驻军的常态防务职责。"
    "本条不涵盖第 14 条经特区政府请求、中央人民政府批准后的协助维持社会治安和救助灾害任务。"
    [.preventAndResistAggression, .performDefenseGuardDuty,
     .manageMilitaryFacilities, .handleForeignMilitaryMatters]

@[legal_model] def art5DefenseDutiesMapping : EnumerationMapping art5DefenseDutiesModel :=
  art5DefenseDutiesModel.mapAtoms
    [("防备和抵抗侵略，保卫香港特别行政区的安全", .preventAndResistAggression),
     ("担负防卫勤务", .performDefenseGuardDuty),
     ("管理军事设施", .manageMilitaryFacilities),
     ("承办有关的涉外军事事宜", .handleForeignMilitaryMatters)]

/-- 第 5 条：核验驻军执行常态防务职责是否归属四项法定职责之一。 -/
@[legal_model] def art5AuthorizedDefenseDuty (withinHkDefenseScope : FactStatus) (d : DefenseDuty) :
    FactStatus :=
  FactStatus.and withinHkDefenseScope (FactStatus.ofBool (art5DefenseDutiesModel.expected.contains d))

@[legal_model] def art5DutyBinding : LegalModel (FactStatus → DefenseDuty → FactStatus) :=
  art5DefenseDutiesModel.withExpected art5AuthorizedDefenseDuty
    "四项法定防务职责在核定属于香港防务范围时均属驻军依法履行之常态职责。"
    "不延伸至第 9 条禁止干预的地方事务。"

theorem art5_defense_duties_complete (s : FactStatus) (d : DefenseDuty) :
    d ∈ art5DefenseDutiesModel.expected ∧ art5AuthorizedDefenseDuty s d = s := by
  cases s <;> cases d <;> decide

/-- 第 6 条：全国人大常委会宣布战争状态或香港进入紧急状态时的职责依据转换。 -/
@[legal_model] structure Art6EmergencyFacts where
  npcscDeclaredWar : FactStatus
  turmoilEndangeringUnityOrSecurity : FactStatus
  beyondHksarGovControl : FactStatus
  npcscDeclaredHkEmergency : FactStatus
  cpgAppliedNationalLawsInHk : FactStatus
  deriving DecidableEq, Repr

/-- 第 6 条紧急/战争触发判定：
(1) 全国人大常委会决定宣布战争状态，或者
(2) 香港特区内发生特区政府不能控制的危及国家统一或安全的动乱且全国人大常委会决定香港进入紧急状态；
并且中央人民政府决定在香港特区实施有关全国性法律。 -/
@[legal_model] def art6PerformUnderNationalLaw (f : Art6EmergencyFacts) : FactStatus :=
  let emergencyBranch := FactStatus.all
    [f.turmoilEndangeringUnityOrSecurity, f.beyondHksarGovControl, f.npcscDeclaredHkEmergency]
  let stateTrigger := FactStatus.or f.npcscDeclaredWar emergencyBranch
  FactStatus.and stateTrigger f.cpgAppliedNationalLawsInHk

@[legal_model] def art6Binding : LegalModel (Art6EmergencyFacts → FactStatus) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 6, "1"⟩
    "全国人民代表大会常务委员会决定宣布战争状态或者因香港特别行政区内发生香港特别行政区政府不能控制的危及国家统一或者安全的动乱而决定香港特别行政区进入紧急状态时，香港驻军根据中央人民政府决定在香港特别行政区实施的全国性法律的规定履行职责。").literalModel
    "战争状态宣布或因特区政府不能控制之危及国家统一/安全动乱宣布紧急状态，与中央人民政府决定在港实施全国性法律共同构成驻军依该全国性法律履行职责的法定前提。"
    "仅刻画第 6 条法定触发结构，不替代基本法第 18 条第 4 款的程序审查。"
    art6PerformUnderNationalLaw
    (externalFacts := ["全国人大常委会决定、动乱性质及可控性评估、中央人民政府决定在港实施之全国性法律。"])

theorem art6_war_branch_sufficient_with_cpg_order (f : Art6EmergencyFacts) :
    (art6PerformUnderNationalLaw f = .established ↔
      f.cpgAppliedNationalLawsInHk = .established ∧
      (f.npcscDeclaredWar = .established ∨
        (f.turmoilEndangeringUnityOrSecurity = .established ∧
         f.beyondHksarGovControl = .established ∧
         f.npcscDeclaredHkEmergency = .established))) ∧
    (art6PerformUnderNationalLaw f = .negated ↔
      f.cpgAppliedNationalLawsInHk = .negated ∨
      (f.npcscDeclaredWar = .negated ∧
        (f.turmoilEndangeringUnityOrSecurity = .negated ∨
         f.beyondHksarGovControl = .negated ∨
         f.npcscDeclaredHkEmergency = .negated))) := by
  rcases f with ⟨w, t, b, e, c⟩
  cases w <;> cases t <;> cases b <;> cases e <;> cases c <;> decide

theorem art6_requires_cpg_national_law_decision (f : Art6EmergencyFacts)
    (hno : f.cpgAppliedNationalLawsInHk = .negated) :
    art6PerformUnderNationalLaw f = .negated := by
  rcases f with ⟨w, t, b, e, c⟩
  simp only at hno
  subst hno
  cases w <;> cases t <;> cases b <;> cases e <;> decide

theorem art6_emergency_requires_uncontrollable_turmoil (f : Art6EmergencyFacts)
    (hnoWar : f.npcscDeclaredWar = .negated) (hctrl : f.beyondHksarGovControl = .negated) :
    art6PerformUnderNationalLaw f = .negated := by
  rcases f with ⟨w, t, b, e, c⟩
  simp only at hnoWar hctrl
  subst hnoWar; subst hctrl
  cases t <;> cases e <;> cases c <;> decide

/-- 第 8 条：对妨碍执行职务行为依法采取措施制止的权限。 -/
@[legal_model] def art8MayStopObstruction
    (isGarrisonPersonnel obstructsOfficialDuty compliesWithHksarApplicableLaw : FactStatus) :
    FactStatus :=
  FactStatus.all [isGarrisonPersonnel, obstructsOfficialDuty, compliesWithHksarApplicableLaw]

@[legal_model] def art8Binding :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 8, "1"⟩
    "香港驻军人员对妨碍其执行职务的行为，可以依照在香港特别行政区实施的法律的规定采取措施予以制止。").literalModel
    "香港驻军人员制止妨碍执行职务行为，须同时满足对象行为妨碍执行职务且所采措施符合在香港特区实施之法律规定两项要件。"
    "「可以」属赋权条款，具体强制手段尺度受在香港特区实施的法律约束。"
    art8MayStopObstruction
    (externalFacts := ["驻军人员身份、妨碍执行职务事实、拟采制止措施是否符合在港实施的法律。"])

theorem art8_stop_obstruction_iff (p o l : FactStatus) :
    (art8MayStopObstruction p o l = .established ↔
      p = .established ∧ o = .established ∧ l = .established) ∧
    (art8MayStopObstruction p o l = .negated ↔
      p = .negated ∨ o = .negated ∨ l = .negated) := by
  cases p <;> cases o <;> cases l <;> decide

/-! ## 第三章：香港驻军与香港特别行政区政府的关系（第 9–15 条） -/

/-- 第 9 条：香港驻军不干预香港特别行政区的地方事务。 -/
@[legal_model] def art9InterventionProhibited
    (isLocalHksarAffair authorizedArt14Assistance : FactStatus) : FactStatus :=
  FactStatus.and isLocalHksarAffair authorizedArt14Assistance.not

@[legal_model] def art9Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 9, "1"⟩ "香港驻军不干预香港特别行政区的地方事务。").literalModel
    "凡属香港特区地方事务且不属于第 14 条依法批准之协助维持治安/救助灾害任务的，香港驻军不得干预。"
    "不干预原则与第 5 条防务职责、第 14 条特区请求并获中央批准的协助任务构成边界区分。"
    art9InterventionProhibited
    (externalFacts := ["涉案事项是否属于香港特区地方事务，以及是否存在第 14 条批准之协助授权。"])

theorem art9_local_affair_without_art14_prohibited (l a : FactStatus) :
    (art9InterventionProhibited l a = .established ↔ l = .established ∧ a = .negated) ∧
    (art9InterventionProhibited l a = .negated ↔ l = .negated ∨ a = .established) ∧
    (l = .established → a = .undetermined → art9InterventionProhibited l a = .undetermined) := by
  cases l <;> cases a <;> decide

/-- 第 10 条第 2 款明列的两类须征求香港驻军意见的载体（与澳门驻军法第 10 条第 3 款含行政法规不同）。 -/
@[legal_model, legal_non_action] inductive HkConsultationInstrument where
  | policyFormulation
  | billDrafting
  deriving DecidableEq, Repr

@[legal_model] def art10InstrumentsModel : LegalModel (List HkConsultationInstrument) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 10, "2"⟩ "香港特别行政区制定政策和拟定法案，涉及香港驻军的，应当征求香港驻军的意见。").literalModel
    "第 10 条第 2 款明确香港特区制定政策和拟定法案涉及香港驻军时，应当征求香港驻军意见。"
    "仅刻画第 10 条第 2 款法定征求意见范围，不赋予驻军对特区立法的否决权。"
    [.policyFormulation, .billDrafting]

@[legal_model] def art10InstrumentsMapping : EnumerationMapping art10InstrumentsModel :=
  art10InstrumentsModel.mapAtoms [("制定政策", .policyFormulation), ("拟定法案", .billDrafting)]

/-- 第 10 条第 1、2 款综合核验：支持防务/保障合法权益义务，以及涉驻军政策/法案征求意见义务。 -/
@[legal_model] structure Art10ObligationsFacts where
  supportsDefenseAndSafeguardsRights : FactStatus
  instrument : Option HkConsultationInstrument
  involvesGarrison : FactStatus
  consultedGarrison : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art10HksarCompliant (f : Art10ObligationsFacts) : FactStatus :=
  let consultRequired :=
    match f.instrument with
    | some _ => f.involvesGarrison
    | none => .negated
  let consultGate :=
    match consultRequired with
    | .established => f.consultedGarrison
    | .negated => .established
    | .undetermined => .undetermined
  FactStatus.and f.supportsDefenseAndSafeguardsRights consultGate

@[legal_model] def art10Binding : LegalModel (Art10ObligationsFacts → FactStatus) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 10, "1"⟩ "香港特别行政区政府应当支持香港驻军履行防务职责，保障香港驻军和香港驻军人员的合法权益。").literalModel
    "特区政府负有支持防务职责与保障合法权益的一般义务；制定政策或拟定法案涉及香港驻军时，还必须征求香港驻军意见。"
    "不涉及香港驻军的政策或法案不触发第 2 款强制征求意见义务；是否涉及驻军未决时保持未定。"
    art10HksarCompliant
    (methods := [.literal, .systematic])
    (supporting := [art10InstrumentsModel.asRelatedSupport "第 10 条第 2 款涉驻军政策与法案征求意见义务。"])
    (externalFacts := ["特区政府支持保障履行情况、文件类别、是否涉及香港驻军及是否已征求意见。"])

theorem art10_involving_garrison_requires_consultation
    (inst : Option HkConsultationInstrument) (s inv cons : FactStatus) :
    (art10HksarCompliant ⟨s, inst, inv, cons⟩ = .established ↔
      s = .established ∧ (inst = none ∨ inv = .negated ∨ (inv = .established ∧ cons = .established))) ∧
    (art10HksarCompliant ⟨s, inst, inv, cons⟩ = .negated ↔
      s = .negated ∨ (inst.isSome = true ∧ inv = .established ∧ cons = .negated)) := by
  cases inst with
  | none => cases s <;> cases inv <;> cases cons <;> decide
  | some i => cases i <;> cases s <;> cases inv <;> cases cons <;> decide

/-- 第 11 条：军事活动涉及香港特区公共利益的事先通报义务。 -/
@[legal_model] def art11PriorNoticeRequired
    (conductingMilitaryActivity involvesHksarPublicInterest : FactStatus) : FactStatus :=
  FactStatus.and conductingMilitaryActivity involvesHksarPublicInterest

@[legal_model] def art11Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 11, "1"⟩
    "香港驻军进行训练、演习等军事活动，涉及香港特别行政区公共利益的，应当事先通报香港特别行政区政府。").literalModel
    "香港驻军进行训练、演习等军事活动且涉及香港特区公共利益时，负有事先通报香港特区政府的义务；不涉及公共利益的内部训练不触发强制事先通报。"
    "「事先通报」属通报义务而非事前审批权。"
    art11PriorNoticeRequired
    (externalFacts := ["是否正在筹划或进行训练、演习等军事活动；该活动是否涉及香港特区公共利益。"])

theorem art11_prior_notice_iff (a p : FactStatus) :
    (art11PriorNoticeRequired a p = .established ↔ a = .established ∧ p = .established) ∧
    (art11PriorNoticeRequired a p = .negated ↔ a = .negated ∨ p = .negated) := by
  cases a <;> cases p <;> decide

/-- 第 12 条第 4 款明列的非驻军禁止擅入军事禁区四类对象。 -/
@[legal_model, legal_non_action] inductive RestrictedZoneEntryTarget where
  | externalPerson
  | vehicle
  | vessel
  | aircraft
  deriving DecidableEq, Repr

@[legal_model] def art12EntryTargetsModel : LegalModel (List RestrictedZoneEntryTarget) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 12, "4"⟩
    "香港驻军以外的人员、车辆、船舶和飞行器未经香港驻军最高指挥官或者其授权的军官批准，不得进入军事禁区。军事禁区的警卫人员有权依法制止擅自进入军事禁区和破坏、危害军事设施的行为。").literalModel
    "第 12 条第 4 款明列香港驻军以外的人员、车辆、船舶和飞行器四类对象，未经最高指挥官或其授权军官批准不得进入军事禁区。"
    "仅刻画军事禁区准入对象与审批主体，不替代具体防务设施保护实施细则。"
    [.externalPerson, .vehicle, .vessel, .aircraft]

@[legal_model] def art12EntryTargetsMapping : EnumerationMapping art12EntryTargetsModel :=
  art12EntryTargetsModel.mapAtoms
    [("人员", .externalPerson), ("车辆", .vehicle), ("船舶", .vessel), ("飞行器", .aircraft)]

/-- 第 12 条五款综合规则输入：设施共同保护（第 1 款）、军事禁区划定公布（第 2 款）、
特区协助维护安全（第 3 款）、非驻军进入行为与批准及破坏危害行为（第 4 款）、禁区内非军事权益依法保护（第 5 款）。 -/
@[legal_model] structure Art12ZoneFacts where
  jointlyProtectsMilitaryFacilities : FactStatus
  delineatedJointly : FactStatus
  announcedByHksarGov : FactStatus
  hksarGovAssistsZoneSecurity : FactStatus
  target : RestrictedZoneEntryTarget
  attemptsOrEntersZone : FactStatus
  approvedByCommander : FactStatus
  approvedByAuthorizedOfficer : FactStatus
  harmsOrEndangersFacility : FactStatus
  protectsNonMilitaryInterestsUnderHkLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第 12 条第 2 款：军事禁区有效设立须经双方会同划定并由香港特区政府宣布位置和范围（与第 1、3、5 款持续治理合规分开判定）。 -/
@[legal_model] def art12ZoneValidlyEstablished (f : Art12ZoneFacts) : FactStatus :=
  FactStatus.and f.delineatedJointly f.announcedByHksarGov

/-- 第 12 条第 4 款前段：非驻军对象进入军事禁区合法，当且仅当获香港驻军最高指挥官或其授权军官之一批准。 -/
@[legal_model] def art12ExternalEntryPermitted (f : Art12ZoneFacts) : FactStatus :=
  let listed := FactStatus.ofBool (art12EntryTargetsModel.expected.contains f.target)
  FactStatus.and listed (FactStatus.or f.approvedByCommander f.approvedByAuthorizedOfficer)

/-- 第 12 条第 4 款后段：军事禁区警卫人员有权依法制止擅自进入军事禁区（须实际进入或试图进入且未经批准）以及破坏、危害军事设施的行为。
即使行为人已获准入，破坏或危害军事设施时警卫人员仍独立享有依法制止权；未进入且未破坏危害者不触发擅入制止。 -/
@[legal_model] def art12GuardMayStop (f : Art12ZoneFacts) : FactStatus :=
  let unauthorizedEntry := FactStatus.and f.attemptsOrEntersZone (art12ExternalEntryPermitted f).not
  FactStatus.or unauthorizedEntry f.harmsOrEndangersFacility

/-- 第 12 条第 1、3、5 款合取：双方共同保护军事设施、香港特区政府协助维护军事禁区安全、驻军依香港法律保护禁区内自然资源/文物古迹/非军事权益三项持续治理义务（与第 2 款设立分开判定）。 -/
@[legal_model] def art12ZoneGovernanceCompliant (f : Art12ZoneFacts) : FactStatus :=
  FactStatus.all
    [f.jointlyProtectsMilitaryFacilities,
     f.hksarGovAssistsZoneSecurity,
     f.protectsNonMilitaryInterestsUnderHkLaw]

@[legal_model] def art12Binding :
    LegalModel ((Art12ZoneFacts → FactStatus) × (Art12ZoneFacts → FactStatus) ×
      (Art12ZoneFacts → FactStatus) × (Art12ZoneFacts → FactStatus)) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 12, "1"⟩ "香港驻军和香港特别行政区政府共同保护香港特别行政区内的军事设施。").literalModel
    "第 12 条四项独立输出分立建模：（1）第 2 款禁区设立（会同划定且由特区政府宣布）；（2）第 4 款前段非驻军准入批准（最高指挥官或其授权军官择一批准）；（3）第 4 款后段警卫依法制止权（实际擅入或破坏、危害军事设施）；（4）第 1、3、5 款禁区治理合规（共同保护军事设施、特区政府协助维护安全、驻军依香港法律保护非军事权益）。"
    "禁区设立与持续治理合规分开判定：特区政府拒绝协助维护安全使治理合规转为否定，但不回溯改变禁区设立或个案准入批准结果；已获准入后破坏军事设施时准入批准仍为肯定而警卫制止权独立成立。"
    (art12ZoneValidlyEstablished, art12ExternalEntryPermitted, art12GuardMayStop,
     art12ZoneGovernanceCompliant)
    (methods := [.literal, .systematic])
    (supporting :=
      [⟨SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 12, "2"⟩ "香港驻军会同香港特别行政区政府划定军事禁区。军事禁区的位置、范围由香港特别行政区政府宣布。",
        .relatedProvision, "第 12 条第 2 款会同划定与特区宣布规则。"⟩,
       ⟨SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 12, "3"⟩ "香港特别行政区政府应当协助香港驻军维护军事禁区的安全。",
        .relatedProvision, "第 12 条第 3 款特区政府协助维护安全义务。"⟩,
       art12EntryTargetsModel.asRelatedSupport "第 12 条第 4 款非驻军准入批准及警卫制止权限。",
       ⟨SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 12, "5"⟩ "香港驻军对军事禁区内的自然资源、文物古迹以及非军事权益，应当依照香港特别行政区的法律予以保护。",
        .relatedProvision, "第 12 条第 5 款禁区内非军事权益依法保护义务。"⟩])
    (externalFacts := ["共同保护设施事实、会同划定与宣布事实、特区协助维护安全事实、是否进入禁区与审批授权效力、是否破坏危害军事设施及禁区内非军事权益保护状况。"])

theorem art12_entry_permitted_iff (f : Art12ZoneFacts) :
    (art12ExternalEntryPermitted f = .established ↔
      f.approvedByCommander = .established ∨ f.approvedByAuthorizedOfficer = .established) ∧
    (art12ExternalEntryPermitted f = .negated ↔
      f.approvedByCommander = .negated ∧ f.approvedByAuthorizedOfficer = .negated) ∧
    (art12GuardMayStop f = .established ↔
      (f.attemptsOrEntersZone = .established ∧
        f.approvedByCommander = .negated ∧ f.approvedByAuthorizedOfficer = .negated) ∨
      f.harmsOrEndangersFacility = .established) ∧
    (art12GuardMayStop f = .negated ↔
      (f.attemptsOrEntersZone = .negated ∨
        f.approvedByCommander = .established ∨ f.approvedByAuthorizedOfficer = .established) ∧
      f.harmsOrEndangersFacility = .negated) ∧
    (f.approvedByCommander = .established → f.harmsOrEndangersFacility = .established →
      art12ExternalEntryPermitted f = .established ∧ art12GuardMayStop f = .established) ∧
    (f.attemptsOrEntersZone = .negated → f.harmsOrEndangersFacility = .negated →
      art12GuardMayStop f = .negated) := by
  rcases f with ⟨jp, d, a, assist, t, ent, c, o, h, p⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases t <;> cases c <;> cases o <;>
      simp [art12ExternalEntryPermitted, art12EntryTargetsModel, SourceText.literalModel,
        LegalModel.literal, FactStatus.ofBool, FactStatus.and, FactStatus.or]
  · cases t <;> cases c <;> cases o <;>
      simp [art12ExternalEntryPermitted, art12EntryTargetsModel, SourceText.literalModel,
        LegalModel.literal, FactStatus.ofBool, FactStatus.and, FactStatus.or]
  · cases t <;> cases ent <;> cases c <;> cases o <;> cases h <;>
      simp [art12GuardMayStop, art12ExternalEntryPermitted, art12EntryTargetsModel,
        SourceText.literalModel, LegalModel.literal, FactStatus.ofBool, FactStatus.and,
        FactStatus.or, FactStatus.not]
  · cases t <;> cases ent <;> cases c <;> cases o <;> cases h <;>
      simp [art12GuardMayStop, art12ExternalEntryPermitted, art12EntryTargetsModel,
        SourceText.literalModel, LegalModel.literal, FactStatus.ofBool, FactStatus.and,
        FactStatus.or, FactStatus.not]
  · intro hc hh
    subst hc; subst hh
    cases t <;> cases ent <;> cases o <;>
      simp [art12GuardMayStop, art12ExternalEntryPermitted, art12EntryTargetsModel,
        SourceText.literalModel, LegalModel.literal, FactStatus.ofBool, FactStatus.and,
        FactStatus.or, FactStatus.not]
  · intro hent hh
    subst hent; subst hh
    simp [art12GuardMayStop, FactStatus.and, FactStatus.or]

theorem art12_zone_requires_both_delineation_and_announcement (f : Art12ZoneFacts) :
    (art12ZoneValidlyEstablished f = .established ↔
      f.delineatedJointly = .established ∧ f.announcedByHksarGov = .established) ∧
    (art12ZoneValidlyEstablished f = .negated ↔
      f.delineatedJointly = .negated ∨ f.announcedByHksarGov = .negated) ∧
    (art12ZoneGovernanceCompliant f = .established ↔
      f.jointlyProtectsMilitaryFacilities = .established ∧
      f.hksarGovAssistsZoneSecurity = .established ∧
      f.protectsNonMilitaryInterestsUnderHkLaw = .established) ∧
    (art12ZoneGovernanceCompliant f = .negated ↔
      f.jointlyProtectsMilitaryFacilities = .negated ∨
      f.hksarGovAssistsZoneSecurity = .negated ∨
      f.protectsNonMilitaryInterestsUnderHkLaw = .negated) ∧
    (∀ s : FactStatus,
      art12ZoneValidlyEstablished { f with hksarGovAssistsZoneSecurity := s } =
        art12ZoneValidlyEstablished f ∧
      art12ExternalEntryPermitted { f with hksarGovAssistsZoneSecurity := s } =
        art12ExternalEntryPermitted f) ∧
    (f.jointlyProtectsMilitaryFacilities = .established →
      f.protectsNonMilitaryInterestsUnderHkLaw = .established →
      art12ZoneGovernanceCompliant { f with hksarGovAssistsZoneSecurity := .established } = .established ∧
      art12ZoneGovernanceCompliant { f with hksarGovAssistsZoneSecurity := .undetermined } = .undetermined ∧
      art12ZoneGovernanceCompliant { f with hksarGovAssistsZoneSecurity := .negated } = .negated) := by
  rcases f with ⟨jp, d, a, assist, t, ent, c, o, h, p⟩
  refine ⟨?_, ?_, ?_, ?_, fun _ => ⟨rfl, rfl⟩, ?_⟩
  · cases d <;> cases a <;> simp [art12ZoneValidlyEstablished, FactStatus.and]
  · cases d <;> cases a <;> simp [art12ZoneValidlyEstablished, FactStatus.and]
  · cases jp <;> cases assist <;> cases p <;>
      simp [art12ZoneGovernanceCompliant, FactStatus.all, FactStatus.and]
  · cases jp <;> cases assist <;> cases p <;>
      simp [art12ZoneGovernanceCompliant, FactStatus.all, FactStatus.and]
  · intro hjp hp
    subst hjp; subst hp
    simp [art12ZoneGovernanceCompliant, FactStatus.all, FactStatus.and]

/-- 第 13 条：军事用地退出防务无偿移交（第 1 款）与特区公共用途换地及全部费用负担（第 2 款）。 -/
@[legal_model] structure Art13PublicUseLandFacts where
  cpgApprovedPublicUse : FactStatus
  replacementSiteAgreedByCpg : FactStatus
  providesNewLandAndFacilities : FactStatus
  hksarBearsAllCosts : FactStatus
  deriving DecidableEq, Repr

/-- 第 13 条第 1 款：不再用于防务目的之军事用地无偿交由特区政府处理的前提。 -/
@[legal_model] def art13FreeHandoverTriggered (cpgApprovedNoLongerDefense : FactStatus) : FactStatus :=
  cpgApprovedNoLongerDefense

/-- 第 13 条第 2 款：特区政府因公共用途使用部分军事用地的四要件合规与费用归属。 -/
@[legal_model] def art13PublicUseReallocationCompliant (f : Art13PublicUseLandFacts) :
    FactStatus × CostBearer :=
  (FactStatus.all [f.cpgApprovedPublicUse, f.replacementSiteAgreedByCpg,
    f.providesNewLandAndFacilities, f.hksarBearsAllCosts], .hksarGovernment)

@[legal_model] def art13CostBearerModel : LegalModel (List CostBearer) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 13, "2"⟩
    "香港特别行政区政府如需将香港驻军的部分军事用地用于公共用途，必须经中央人民政府批准；经批准的，香港特别行政区政府应当在中央人民政府同意的地点，为香港驻军重新提供军事用地和军事设施，并负担所有费用。").literalModel
    "第 13 条第 2 款规定特区政府因公共用途占用部分军事用地时，由香港特别行政区政府负担重建军事用地与设施的全部费用。"
    "与第 4 条中央人民政府负担常规驻军费用构成显性区分。"
    [.hksarGovernment]

@[legal_model] def art13CostBearerMapping : EnumerationMapping art13CostBearerModel :=
  art13CostBearerModel.mapAtoms [("香港特别行政区政府", .hksarGovernment)]

@[legal_model] def art13Binding :
    LegalModel ((FactStatus → FactStatus) × (Art13PublicUseLandFacts → FactStatus × CostBearer)) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 13, "1"⟩
    "香港驻军的军事用地，经中央人民政府批准不再用于防务目的的，无偿交由香港特别行政区政府处理。").literalModel
    "第 13 条区分两类军事用地处置：经中央批准退出防务用途的无偿移交特区；因特区公共用途部分占用的须经中央批准，由特区在中央同意地点重建用地和设施并负担所有费用。"
    "两类处置均以中央人民政府批准为前置条件。"
    (art13FreeHandoverTriggered, art13PublicUseReallocationCompliant)
    (methods := [.literal, .systematic])
    (supporting := [art13CostBearerModel.asRelatedSupport "第 13 条第 2 款公共用途换地及费用归属。"])
    (externalFacts := ["中央人民政府批准决定、替代地点同意、用地与设施提供及费用承担事实。"])

/-- 第 4 条与第 13 条第 2 款跨条费用归属对照定理：常规驻军费用由中央负担，而特区公共用途换地费用由香港特区政府负担。 -/
theorem art4_vs_art13_cost_bearer_contrast (f : Art13PublicUseLandFacts) :
    art4RegularExpenseBearer .established = some .centralPeoplesGovernment ∧
    (art13PublicUseReallocationCompliant f).2 = .hksarGovernment := by
  exact ⟨rfl, rfl⟩

theorem art13_public_use_compliant_iff (s : FactStatus) (f : Art13PublicUseLandFacts) :
    (art13FreeHandoverTriggered s = s) ∧
    ((art13PublicUseReallocationCompliant f).1 = .established ↔
      f.cpgApprovedPublicUse = .established ∧
      f.replacementSiteAgreedByCpg = .established ∧
      f.providesNewLandAndFacilities = .established ∧
      f.hksarBearsAllCosts = .established) ∧
    ((art13PublicUseReallocationCompliant f).1 = .negated ↔
      f.cpgApprovedPublicUse = .negated ∨
      f.replacementSiteAgreedByCpg = .negated ∨
      f.providesNewLandAndFacilities = .negated ∨
      f.hksarBearsAllCosts = .negated) ∧
    ((art13PublicUseReallocationCompliant f).2 = .hksarGovernment) := by
  rcases f with ⟨a, b, c, d⟩
  refine ⟨rfl, ?_, ?_, rfl⟩ <;> (cases a <;> cases b <;> cases c <;> cases d <;> decide)

/-- 第 14 条：协助维持社会治安和救助灾害的请求—批准—军委命令—安排与指挥分离—特区法律赋权全链。 -/
@[legal_model, legal_non_action] inductive AssistanceMission where
  | maintainPublicOrder
  | disasterRelief
  deriving DecidableEq, Repr

@[legal_model] def art14MissionsModel : LegalModel (List AssistanceMission) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 14, "1"⟩
    "香港特别行政区政府根据香港特别行政区基本法的规定，在必要时可以向中央人民政府请求香港驻军协助维持社会治安和救助灾害。").literalModel
    "第 14 条第 1 款明列香港特区政府在必要时可请求香港驻军协助的两类任务：维持社会治安和救助灾害。"
    "不构成驻军自行决定介入香港地方治安的授权。"
    [.maintainPublicOrder, .disasterRelief]

@[legal_model] def art14MissionsMapping : EnumerationMapping art14MissionsModel :=
  art14MissionsModel.mapAtoms [("维持社会治安", .maintainPublicOrder), ("救助灾害", .disasterRelief)]

@[legal_model] structure Art14DeploymentFacts where
  mission : AssistanceMission
  hksarGovRequested : FactStatus
  cpgApproved : FactStatus
  cmcOrderedDispatch : FactStatus
  arrangedByHksarGov : FactStatus
  commandedByCommanderOrAuthorized : FactStatus
  exercisesHksarLawPowers : FactStatus
  returnsUponCompletion : FactStatus
  deriving DecidableEq, Repr

/-- 第 14 条第 1–2 款：派出部队执行协助任务的三级前置授权链（特区请求 + 中央批准 + 军委命令）。 -/
@[legal_model] def art14DispatchAuthorized (f : Art14DeploymentFacts) : FactStatus :=
  let listed := FactStatus.ofBool (art14MissionsModel.expected.contains f.mission)
  FactStatus.all [listed, f.hksarGovRequested, f.cpgApproved, f.cmcOrderedDispatch]

/-- 第 14 条第 1–4 款：派出授权、特区政府安排下驻军指挥官指挥、行使特区法律权力及任务完成即返回驻地的全链合规判定。 -/
@[legal_model] def art14FullOperationCompliant (f : Art14DeploymentFacts) : FactStatus :=
  FactStatus.all
    [art14DispatchAuthorized f, f.arrangedByHksarGov,
     f.commandedByCommanderOrAuthorized, f.exercisesHksarLawPowers, f.returnsUponCompletion]

@[legal_model] def art14Binding :
    LegalModel ((Art14DeploymentFacts → FactStatus) × (Art14DeploymentFacts → FactStatus)) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 14, "2"⟩
    "香港特别行政区政府的请求经中央人民政府批准后，香港驻军根据中央军事委员会的命令派出部队执行协助维持社会治安和救助灾害的任务，任务完成后即返回驻地。").literalModel
    "协助维持社会治安或救助灾害须严格经特区政府请求、中央人民政府批准、中央军委下令三级程序，在特区政府安排下由驻军最高指挥官或授权军官指挥，行使香港特区法律规定之权力，任务完成即返回驻地。"
    "缺少任一前置审批或指挥归属错置均不满足第 14 条合规要件。"
    (art14DispatchAuthorized, art14FullOperationCompliant)
    (methods := [.literal, .systematic])
    (supporting :=
      [art14MissionsModel.asRelatedSupport "第 14 条第 1 款特区政府请求权。",
       ⟨SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 14, "3"⟩
         "香港驻军协助维持社会治安和救助灾害时，在香港特别行政区政府的安排下，由香港驻军最高指挥官或者其授权的军官实施指挥。",
         .relatedProvision, "第 14 条第 3 款特区政府安排与驻军指挥官指挥的权责分离。"⟩,
       ⟨SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 14, "4"⟩
         "香港驻军人员在协助维持社会治安和救助灾害时，行使香港特别行政区法律规定的权力。",
         .relatedProvision, "第 14 条第 4 款执行协助任务时行使香港特区法律规定的权力。"⟩])
    (externalFacts := ["特区请求、中央批准、军委命令、特区安排、指挥主体、权力依据及返营执行情况。"])

theorem art14_dispatch_authorized_iff (f : Art14DeploymentFacts) :
    (art14DispatchAuthorized f = .established ↔
      f.hksarGovRequested = .established ∧
      f.cpgApproved = .established ∧
      f.cmcOrderedDispatch = .established) ∧
    (art14DispatchAuthorized f = .negated ↔
      f.hksarGovRequested = .negated ∨
      f.cpgApproved = .negated ∨
      f.cmcOrderedDispatch = .negated) := by
  rcases f with ⟨m, r, a, o, arr, cmd, pow, ret⟩
  cases m <;> cases r <;> cases a <;> cases o <;>
    simp [art14DispatchAuthorized, art14MissionsModel, SourceText.literalModel,
      LegalModel.literal, FactStatus.ofBool, FactStatus.all, FactStatus.and]

theorem art14_full_operation_compliant_iff (f : Art14DeploymentFacts) :
    (art14FullOperationCompliant f = .established ↔
      f.hksarGovRequested = .established ∧
      f.cpgApproved = .established ∧
      f.cmcOrderedDispatch = .established ∧
      f.arrangedByHksarGov = .established ∧
      f.commandedByCommanderOrAuthorized = .established ∧
      f.exercisesHksarLawPowers = .established ∧
      f.returnsUponCompletion = .established) ∧
    (art14FullOperationCompliant f = .negated ↔
      f.hksarGovRequested = .negated ∨
      f.cpgApproved = .negated ∨
      f.cmcOrderedDispatch = .negated ∨
      f.arrangedByHksarGov = .negated ∨
      f.commandedByCommanderOrAuthorized = .negated ∨
      f.exercisesHksarLawPowers = .negated ∨
      f.returnsUponCompletion = .negated) := by
  rcases f with ⟨m, r, a, o, arr, cmd, pow, ret⟩
  constructor
  · simp [art14FullOperationCompliant, art14DispatchAuthorized, art14MissionsModel,
      SourceText.literalModel, LegalModel.literal, FactStatus.ofBool,
      FactStatus.all_eq_established_iff, and_assoc]
    cases m <;> simp
  · have hm : (art14MissionsModel.expected.elem m) = true := by cases m <;> rfl
    simp only [art14FullOperationCompliant, art14DispatchAuthorized, hm, FactStatus.ofBool,
      factStatus_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, reduceCtorEq, false_or, or_assoc]

theorem art14_no_dispatch_without_cmc_order (f : Art14DeploymentFacts)
    (hno : f.cmcOrderedDispatch = .negated) :
    art14DispatchAuthorized f = .negated ∧ art14FullOperationCompliant f = .negated := by
  rcases f with ⟨m, r, a, o, arr, cmd, pow, ret⟩
  simp only at hno
  subst hno
  cases m <;> cases r <;> cases a <;> cases arr <;> cases cmd <;> cases pow <;> cases ret <;> decide

/-- 第 15 条：香港驻军与香港特区政府建立必要联系、协商处理与驻军有关事宜的义务。 -/
@[legal_model] def art15LiaisonCompliant
    (necessaryLiaisonEstablished handledByConsultation : FactStatus) : FactStatus :=
  FactStatus.and necessaryLiaisonEstablished handledByConsultation

@[legal_model] def art15Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 15, "1"⟩ "香港驻军和香港特别行政区政府应当建立必要的联系，协商处理与驻军有关的事宜。").literalModel
    "双方应当建立必要联系并通过协商处理涉驻军有关事宜。"
    "「必要的联系」的具体机制层级由双方在实务中确定。"
    art15LiaisonCompliant
    (externalFacts := ["是否建立必要联系渠道，以及涉驻军有关事宜是否经协商处理。"])

theorem art15_liaison_compliant_iff (l c : FactStatus) :
    (art15LiaisonCompliant l c = .established ↔ l = .established ∧ c = .established) ∧
    (art15LiaisonCompliant l c = .negated ↔ l = .negated ∨ c = .negated) := by
  cases l <;> cases c <;> decide

/-! ## 第四章：香港驻军人员的义务与纪律（第 16–19 条） -/

/-- 第 16 条明列的香港驻军人员五项法定基本义务。 -/
@[legal_model, legal_non_action] inductive GarrisonPersonnelDuty where
  | loyaltyAndSecurity
  | obeyLawsAndMilitaryDiscipline
  | respectOrgansSystemAndLifestyle
  | cherishPublicAndPrivateProperty
  | observeSocialMoralityAndCivility
  deriving DecidableEq, Repr

@[legal_model] def art16DutiesModel : LegalModel (List GarrisonPersonnelDuty) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 16, "1"⟩
    "香港驻军人员应当履行下列义务：\n（一）忠于祖国，履行职责，维护祖国的安全、荣誉和利益，维护香港的安全；\n（二）遵守全国性的法律和香港特别行政区的法律，遵守军队的纪律；\n（三）尊重香港特别行政区政权机构，尊重香港特别行政区的社会制度和生活方式；\n（四）爱护香港特别行政区的公共财产和香港居民及其他人的私有财产；\n（五）遵守社会公德，讲究文明礼貌。").literalModel
    "第 16 条以五项完整列举香港驻军人员须同时履行的基本义务，包括遵守全国性法律、香港特区法律与军队纪律。"
    "仅核验五项义务的合取履行结构，具体违纪或违法后果另见第 19 条。"
    [.loyaltyAndSecurity, .obeyLawsAndMilitaryDiscipline, .respectOrgansSystemAndLifestyle,
     .cherishPublicAndPrivateProperty, .observeSocialMoralityAndCivility]

@[legal_model] def art16DutiesMapping : EnumerationMapping art16DutiesModel :=
  art16DutiesModel.mapAtoms
    [("忠于祖国，履行职责，维护祖国的安全、荣誉和利益，维护香港的安全", .loyaltyAndSecurity),
     ("遵守全国性的法律和香港特别行政区的法律，遵守军队的纪律", .obeyLawsAndMilitaryDiscipline),
     ("尊重香港特别行政区政权机构，尊重香港特别行政区的社会制度和生活方式", .respectOrgansSystemAndLifestyle),
     ("爱护香港特别行政区的公共财产和香港居民及其他人的私有财产", .cherishPublicAndPrivateProperty),
     ("遵守社会公德，讲究文明礼貌", .observeSocialMoralityAndCivility)]

@[legal_model] def art16AllDutiesFulfilled (statusOf : GarrisonPersonnelDuty → FactStatus) : FactStatus :=
  FactStatus.all (art16DutiesModel.expected.map statusOf)

@[legal_model] def art16FulfillmentBinding :
    LegalModel ((GarrisonPersonnelDuty → FactStatus) → FactStatus) :=
  art16DutiesModel.withExpected art16AllDutiesFulfilled
    "香港驻军人员须同时履行全部五项法定义务，任一项确认未履行即构成整体不合规。"
    "各项义务的实务评价依赖外部事实核定。"

theorem art16_all_duties_fulfilled_iff (st : GarrisonPersonnelDuty → FactStatus) :
    (art16AllDutiesFulfilled st = .established ↔
      ∀ d : GarrisonPersonnelDuty, st d = .established) ∧
    (art16AllDutiesFulfilled st = .negated ↔
      ∃ d : GarrisonPersonnelDuty, st d = .negated) := by
  unfold art16AllDutiesFulfilled art16DutiesModel
  simp only [SourceText.literalModel, LegalModel.literal, List.map,
    FactStatus.all_eq_established_iff, factStatus_all_eq_negated_iff,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · constructor
    · intro h d; cases d <;> exact h _ (by simp)
    · intro h x hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact h _
  · constructor
    · rintro ⟨_, (rfl | rfl | rfl | rfl | rfl), hneg⟩ <;> exact ⟨_, hneg⟩
    · rintro ⟨d, hneg⟩; cases d <;> exact ⟨_, by simp, hneg⟩

/-- 第 17 条明列的三类香港驻军人员不得参加的香港本地组织。 -/
@[legal_model, legal_non_action] inductive ProhibitedHkOrgType where
  | politicalOrg
  | religiousOrg
  | socialOrg
  deriving DecidableEq, Repr

@[legal_model] def art17OrgTypesModel : LegalModel (List ProhibitedHkOrgType) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 17, "1"⟩ "香港驻军人员不得参加香港的政治组织、宗教组织和社会团体。").literalModel
    "第 17 条禁止香港驻军人员参加香港的政治组织、宗教组织和社会团体三类组织。"
    "仅规范香港本地三类组织的参加禁令，不改变驻军人员在军队内部依法参加的组织生活。"
    [.politicalOrg, .religiousOrg, .socialOrg]

@[legal_model] def art17OrgTypesMapping : EnumerationMapping art17OrgTypesModel :=
  art17OrgTypesModel.mapAtoms
    [("政治组织", .politicalOrg), ("宗教组织", .religiousOrg), ("社会团体", .socialOrg)]

@[legal_model, legal_organization_use] def art17OrgTypesOrgRefs :
    OrganizationReferences art17OrgTypesMapping :=
  art17OrgTypesMapping.orgRefs fun
    | .socialOrg => some (.organizationType CnLaw.Semantics.Constitution.IndependentPowers.socialGroupType)
    | _ => none

@[legal_model] def art17MembershipProhibited (isGarrisonPersonnel : FactStatus)
    (inPolitical inReligious inSocial : FactStatus) : FactStatus :=
  FactStatus.and isGarrisonPersonnel (FactStatus.or (FactStatus.or inPolitical inReligious) inSocial)

@[legal_model] def art17Binding :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  art17OrgTypesModel.withExpected art17MembershipProhibited
    "香港驻军人员参加香港政治组织、宗教组织或社会团体任一类，均触发第 17 条绝对禁止。"
    "三类均确认未参加时才排除本条违禁；任一类别未核定且其余未证成时保持未定。"

theorem art17_membership_prohibited_iff (p pol rel soc : FactStatus) :
    (art17MembershipProhibited p pol rel soc = .established ↔
      p = .established ∧ (pol = .established ∨ rel = .established ∨ soc = .established)) ∧
    (art17MembershipProhibited p pol rel soc = .negated ↔
      p = .negated ∨ (pol = .negated ∧ rel = .negated ∧ soc = .negated)) := by
  cases p <;> cases pol <;> cases rel <;> cases soc <;> decide

/-- 第 18 条：驻军机构与驻军人员的非对称禁令（两者均禁营利经营，人员另禁与军人职责不相称的其他任何活动）。 -/
@[legal_model, legal_non_action] inductive Art18Subject where
  | garrisonUnit
  | garrisonPersonnel
  deriving DecidableEq, Repr

@[legal_model] def art18SubjectsModel : LegalModel (List Art18Subject) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 18, "1"⟩
    "香港驻军和香港驻军人员不得以任何形式从事营利性经营活动。香港驻军人员并不得从事与军人职责不相称的其他任何活动。").literalModel
    "第 18 条区分香港驻军（整体机构）与香港驻军人员（个人）：前者和后者均禁止从事任何形式营利性经营活动，后者额外禁止与军人职责不相称的其他任何活动。"
    "「与军人职责不相称」属开放标准，须由外部结合军队纪律核定。"
    [.garrisonUnit, .garrisonPersonnel]

@[legal_model] def art18SubjectsMapping : EnumerationMapping art18SubjectsModel :=
  art18SubjectsModel.mapAtoms [("香港驻军", .garrisonUnit), ("香港驻军人员", .garrisonPersonnel)]

@[legal_model] def art18ActivityProhibited (subj : Art18Subject)
    (forProfitBusiness incompatibleWithMilitaryDuty : FactStatus) : FactStatus :=
  match subj with
  | .garrisonUnit => forProfitBusiness
  | .garrisonPersonnel => FactStatus.or forProfitBusiness incompatibleWithMilitaryDuty

@[legal_model] def art18Binding :
    LegalModel (Art18Subject → FactStatus → FactStatus → FactStatus) :=
  art18SubjectsModel.withExpected art18ActivityProhibited
    "对驻军机构仅第 18 条前句营利性经营活动禁令直接触发；对驻军人员则营利性经营活动或与军人职责不相称之非营利活动均触发禁令。"
    "驻军机构若涉其他越权行为另受第 5 条、第 9 条规制。"

theorem art18_personnel_broader_than_unit_for_nonprofit_incompatible
    (subj : Art18Subject) (fp inc : FactStatus) :
    (art18ActivityProhibited .garrisonUnit fp inc = fp) ∧
    (art18ActivityProhibited .garrisonPersonnel fp inc = FactStatus.or fp inc) ∧
    (art18ActivityProhibited .garrisonPersonnel .negated .established = .established ∧
     art18ActivityProhibited .garrisonUnit .negated .established = .negated) ∧
    (subj = .garrisonPersonnel → fp = .negated → inc = .undetermined →
      art18ActivityProhibited subj fp inc = .undetermined) := by
  cases subj <;> cases fp <;> cases inc <;> decide

/-- 第 19 条：违法追究法律责任与违纪给予纪律处分双轨规则。 -/
@[legal_model] structure Art19LiabilityOutcome where
  pursueLegalLiability : FactStatus
  imposeDisciplinarySanction : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art19Accountability
    (violatesNationalLaw violatesHksarLaw violatesMilitaryDiscipline : FactStatus) :
    Art19LiabilityOutcome :=
  { pursueLegalLiability := FactStatus.or violatesNationalLaw violatesHksarLaw
    imposeDisciplinarySanction := violatesMilitaryDiscipline }

@[legal_model] def art19Binding :
    LegalModel (FactStatus → FactStatus → FactStatus → Art19LiabilityOutcome) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 19, "1"⟩ "香港驻军人员违反全国性的法律和香港特别行政区的法律的，依法追究法律责任。").literalModel
    "香港驻军人员违反全国性法律或香港特区法律的依法追究法律责任；违反军队纪律的给予纪律处分；两轨并行互不排斥。"
    "本条仅判定双轨责任触发，不替代第 20 条刑事管辖划分或具体量刑/处分幅度。"
    art19Accountability
    (methods := [.literal, .systematic])
    (supporting :=
      [⟨SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 19, "2"⟩ "香港驻军人员违反军队纪律的，给予纪律处分。",
        .relatedProvision, "第 19 条第 2 款违纪处分轨。"⟩])
    (externalFacts := ["是否违反全国性法律、是否违反香港特区法律、是否违反军队纪律。"])

theorem art19_dual_track_iff (n h d : FactStatus) :
    ((art19Accountability n h d).pursueLegalLiability = .established ↔
      n = .established ∨ h = .established) ∧
    ((art19Accountability n h d).pursueLegalLiability = .negated ↔
      n = .negated ∧ h = .negated) ∧
    ((art19Accountability n h d).imposeDisciplinarySanction = d) := by
  cases n <;> cases h <;> cases d <;> decide

/-! ## 第六章：附则（第 28–30 条） -/

/-- 第 28 条：军事司法机关与香港特区法院及有关执法机关协商进行司法联系与相互协助。 -/
@[legal_model] def art28JudicialAssistanceAuthorized
    (involvesMilitaryJudicialAndHkOrgans agreedViaConsultation : FactStatus) : FactStatus :=
  FactStatus.and involvesMilitaryJudicialAndHkOrgans agreedViaConsultation

@[legal_model] def art28Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 28, "1"⟩
    "军事司法机关可以与香港特别行政区法院和有关执法机关通过协商进行司法方面的联系和相互提供协助。").literalModel
    "军事司法机关与香港特区法院及有关执法机关可通过协商建立司法联系并相互提供协助。"
    "「可以」属赋权规范，具体协助事项以双方协商为前提。"
    art28JudicialAssistanceAuthorized
    (externalFacts := ["参与主体是否属法定双方机关，以及是否经双方协商开展联系与协助。"])

theorem art28_judicial_assistance_iff (o c : FactStatus) :
    (art28JudicialAssistanceAuthorized o c = .established ↔
      o = .established ∧ c = .established) ∧
    (art28JudicialAssistanceAuthorized o c = .negated ↔
      o = .negated ∨ c = .negated) := by
  cases o <;> cases c <;> decide

/-- 第 29 条：本法专属解释权主体（全国人民代表大会常务委员会）。 -/
@[legal_model, legal_non_action] inductive InterpretationOrgan where
  | npcStandingCommittee
  | otherOrgan
  deriving DecidableEq, Repr

attribute [legal_auxiliary "用于对照非全国人大常委会的其他机关不享有第 29 条专属法定解释权"]
  InterpretationOrgan.otherOrgan

@[legal_model] def art29InterpreterModel : LegalModel (List InterpretationOrgan) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 29, "1"⟩ "本法的解释权属于全国人民代表大会常务委员会。").literalModel
    "第 29 条将《香港特别行政区驻军法》的法定解释权专属授予全国人民代表大会常务委员会。"
    "不排除法院在个案适用中进行具体司法理解，但终局立法解释权专属全国人大常委会。"
    [.npcStandingCommittee]

@[legal_model] def art29InterpreterMapping : EnumerationMapping art29InterpreterModel :=
  art29InterpreterModel.mapAtoms [("全国人民代表大会常务委员会", .npcStandingCommittee)]

@[legal_model, legal_organization_use] def art29InterpreterOrgRefs :
    OrganizationReferences art29InterpreterMapping :=
  art29InterpreterMapping.uniformOrgId CnLaw.Semantics.OrganizationAuthority.npcscIdentity.expected

@[legal_model] def art29HasInterpretationPower (org : InterpretationOrgan) : Bool :=
  org == .npcStandingCommittee

@[legal_model] def art29PowerBinding : LegalModel (InterpretationOrgan → Bool) :=
  art29InterpreterModel.withExpected art29HasInterpretationPower
    "仅全国人民代表大会常务委员会享有第 29 条明定的本法解释权。"
    "其他机关不享有本条意义上的法定解释权。"

theorem art29_only_npcsc_has_interpretation_power (org : InterpretationOrgan) :
    art29HasInterpretationPower org = true ↔ org = .npcStandingCommittee := by
  cases org <;> decide

/-- 第 30 条：精确公历施行日期边界（1997 年 7 月 1 日），采用 `CnLaw.TimePeriod.Ymd` 并对非法公历日 fail-closed 返回 `none`。 -/
@[legal_model] def art30EffectiveDate : Ymd := ⟨1997, 7, 1⟩

@[legal_model] def art30IsInForceOn (queryDate : Ymd) : Option Bool :=
  if !queryDate.valid then none
  else some (art30EffectiveDate.le queryDate)

@[legal_model] def art30Binding : LegalModel (Ymd × (Ymd → Option Bool)) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 30, "1"⟩ "本法自1997年7月1日起施行。").literalModel
    "本法自 1997 年 7 月 1 日起施行；1997 年 7 月 1 日当日及之后返回 some true，此前合法公历日返回 some false，非法公历日 fail-closed 返回 none。"
    "仅刻画第 30 条明文施行起点，不涉及后续修法或废止事件。"
    (art30EffectiveDate, art30IsInForceOn)
    (assumptions := ["施行当日计入有效区间，采用公历 Ymd 精确日序比较。"])

theorem art30_effective_date_boundaries :
    art30IsInForceOn ⟨1997, 6, 30⟩ = some false ∧
    art30IsInForceOn ⟨1997, 7, 1⟩ = some true ∧
    art30IsInForceOn ⟨1997, 7, 2⟩ = some true ∧
    art30IsInForceOn ⟨1997, 2, 29⟩ = none := by
  decide

theorem art30_in_force_iff (d : Ymd) :
    (art30IsInForceOn d = none ↔ d.valid = false) ∧
    (art30IsInForceOn d = some true ↔ d.valid = true ∧ art30EffectiveDate.le d = true) ∧
    (art30IsInForceOn d = some false ↔ d.valid = true ∧ art30EffectiveDate.le d = false) := by
  unfold art30IsInForceOn
  cases hv : d.valid <;> cases hle : art30EffectiveDate.le d <;> simp

/-! ## NormVerify 规范映射与结构化对照投影（第 1–6、8–19、28–30 条）

本节将本模块所覆盖全部条款与 `CnLawNational.N.Constitutional.S030` 逐条对照：
- **第 1 条（`i_0[0]`）**：上游规范抽取将立法主体误标为「中央人民政府」并遗漏「根据宪法和香港特别行政区基本法」，故仅保留逐字原文映射而不声明 `@[norm_projection]`（如实保持 `partial`）；
- **第 5 条（`i_5[0]`）**：上游 `quote` 仅覆盖引导句「香港驻军履行下列防务职责：」而截断（一）至（四）项原文，故仅对引导句投影并由 `art5DefenseDutiesMapping` 完整覆盖四项逐字原文（如实保持 `partial`）；
- **第 13 条第 1 款（`i_19[0..1]`）**：`i_19[0]` 准确刻画中央人民政府批准军事用地不再用于防务目的的职权，故收窄投影至前半句；`i_19[1]` 将「无偿交由香港特别行政区政府处理」误抽取为香港特区政府「无偿处理军事用地」之义务，故不予投影，保留后半句逐字原文映射（如实保持 `partial`）；
- **第 16 条（`i_26[0..4]`）**：以 `art16IntroProjection`（`introductionSuffix`）对接总起引导句，并以 `art16DutiesProjection` 直接对照既有 `art16DutiesMapping` 全部五项义务，实现 100% 完整对照。
-/

/-- 本模块 NormVerify 逐条对照的条款切面枚举。 -/
@[legal_model, legal_non_action] inductive DutiesNormClause where
  | art1FullText
  | art2Definition
  | art3p1Command
  | art3p2Rotation
  | art4Expense
  | art5Intro
  | art6Emergency
  | art8StopObstruction
  | art9NoIntervention
  | art10p1Support
  | art10p2Consult
  | art11PriorNotice
  | art12p1Protect
  | art12p2Delineate
  | art12p3Assist
  | art12p4NoEntry
  | art12p4GuardStop
  | art12p5ProtectResources
  | art13p1Approval
  | art13p1HandoverText
  | art13p2Approval
  | art13p2Replacement
  | art14p1Request
  | art14p2Dispatch
  | art14p3Command
  | art14p4Powers
  | art15Liaison
  | art16Intro
  | art16Item1
  | art16Item2
  | art16Item3
  | art16Item4
  | art16Item5
  | art17NoOrgMembership
  | art18ProfitProhibition
  | art18IncompatibleProhibition
  | art19p1LegalLiability
  | art19p2Discipline
  | art28JudicialAssistance
  | art29Interpretation
  | art30Effective
  deriving DecidableEq, Repr

/-- 第 1 条整条原文逐字映射（上游 `i_0[0]` 误将主体标为「中央人民政府」且漏抽双法依据，故不加 `@[norm_projection]`）。 -/
@[legal_model] def art1NormTextModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 1, "1"⟩
    "为了保障中央人民政府派驻香港特别行政区负责防务的军队依法履行职责，维护国家的主权、统一、领土完整和香港的安全，根据宪法和香港特别行政区基本法，制定本法。").literalModel
    "第 1 条整条逐字原文映射；因上游抽取错标立法主体且遗漏宪法与基本法依据，本条保持未投影的诚实部分覆盖状态。"
    "不替上游错抽记录签发 `@[norm_projection]`。"
    [.art1FullText]

@[legal_model] def art1NormTextMapping : EnumerationMapping art1NormTextModel :=
  art1NormTextModel.mapSingleExplicit
    "为了保障中央人民政府派驻香港特别行政区负责防务的军队依法履行职责，维护国家的主权、统一、领土完整和香港的安全，根据宪法和香港特别行政区基本法，制定本法。"
    [.art1FullText]

@[legal_model] def art2NormModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 2, "1"⟩
    "中央人民政府派驻香港特别行政区负责防务的军队，由中国人民解放军陆军、海军、空军部队组成，称中国人民解放军驻香港部队（以下称香港驻军）。").literalModel
    "第 2 条界定中央人民政府派驻香港特区负责防务的军队组成与法定称谓。"
    "对应 `CnLawNational.N.Constitutional.S030.i_1`。"
    [.art2Definition]

@[legal_model] def art2NormMapping : EnumerationMapping art2NormModel :=
  art2NormModel.mapSingleExplicit
    "中央人民政府派驻香港特别行政区负责防务的军队，由中国人民解放军陆军、海军、空军部队组成，称中国人民解放军驻香港部队（以下称香港驻军）。"
    [.art2Definition]

@[norm_projection] def art2NormProjection : EnumerationProjection art2NormModel :=
  EnumerationProjection.statement .composition "中央人民政府派驻香港特别行政区负责防务的军队"
    (art2NormMapping.decodeExact
      "由中国人民解放军陆军、海军、空军部队组成，称中国人民解放军驻香港部队（以下称香港驻军）"
      "中央人民政府派驻香港特别行政区负责防务的军队，由中国人民解放军陆军、海军、空军部队组成，称中国人民解放军驻香港部队（以下称香港驻军）。")
    (wrongActors := ["香港特别行政区政府"])

@[legal_model] def art3p1NormModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 3, "1"⟩
    "香港驻军由中华人民共和国中央军事委员会领导，其员额根据香港特别行政区防务的需要确定。").literalModel
    "第 3 条第 1 款确立中央军委对香港驻军的领导权及员额确定原则。"
    "对应 `CnLawNational.N.Constitutional.S030.i_2`。"
    [.art3p1Command]

@[legal_model] def art3p1NormMapping : EnumerationMapping art3p1NormModel :=
  art3p1NormModel.mapSingleExplicit
    "香港驻军由中华人民共和国中央军事委员会领导，其员额根据香港特别行政区防务的需要确定。"
    [.art3p1Command]

@[norm_projection] def art3p1NormProjection : EnumerationProjection art3p1NormModel :=
  EnumerationProjection.statement .authority "中华人民共和国中央军事委员会"
    (art3p1NormMapping.decodeExact
      "领导香港驻军，其员额根据香港特别行政区防务的需要确定"
      "香港驻军由中华人民共和国中央军事委员会领导，其员额根据香港特别行政区防务的需要确定。")
    (wrongActors := ["香港特别行政区政府"])

@[legal_model] def art3p2NormModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 3, "2"⟩
    "香港驻军实行人员轮换制度。").literalModel
    "第 3 条第 2 款确立香港驻军人员轮换制度。"
    "对应 `CnLawNational.N.Constitutional.S030.i_3`。"
    [.art3p2Rotation]

@[legal_model] def art3p2NormMapping : EnumerationMapping art3p2NormModel :=
  art3p2NormModel.mapSingleExplicit "香港驻军实行人员轮换制度。" [.art3p2Rotation]

@[norm_projection] def art3p2NormProjection : EnumerationProjection art3p2NormModel :=
  EnumerationProjection.statement .other "香港驻军"
    (art3p2NormMapping.decodeExact "实行人员轮换制度" "香港驻军实行人员轮换制度。")
    (wrongActors := ["香港特别行政区政府"])

@[legal_model] def art4NormModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 4, "1"⟩
    "香港驻军费用由中央人民政府负担。").literalModel
    "第 4 条规定香港驻军费用由中央人民政府负担。"
    "对应 `CnLawNational.N.Constitutional.S030.i_4`。"
    [.art4Expense]

@[legal_model] def art4NormMapping : EnumerationMapping art4NormModel :=
  art4NormModel.mapSingleExplicit "香港驻军费用由中央人民政府负担。" [.art4Expense]

@[norm_projection] def art4NormProjection : EnumerationProjection art4NormModel :=
  EnumerationProjection.statement .duty "中央人民政府"
    (art4NormMapping.decodeExact "负担香港驻军费用" "香港驻军费用由中央人民政府负担。")
    (wrongActors := ["香港特别行政区政府"])

@[legal_model] def art5IntroNormModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 5, "1"⟩
    "香港驻军履行下列防务职责：").literalModel
    "第 5 条防务职责总起引导句对照；具体（一）至（四）项原文已由 `art5DefenseDutiesMapping` 完整逐字映射，因上游 `i_5[0].quote` 截断四项正文而仅投影引导句。"
    "对应 `CnLawNational.N.Constitutional.S030.i_5`。"
    [.art5Intro]

@[legal_model] def art5IntroNormMapping : EnumerationMapping art5IntroNormModel :=
  art5IntroNormModel.mapSingleExplicit "香港驻军履行下列防务职责：" [.art5Intro]

@[norm_projection] def art5IntroNormProjection : EnumerationProjection art5IntroNormModel :=
  EnumerationProjection.statement .duty "香港驻军"
    (art5IntroNormMapping.decodeExact
      "履行防备和抵抗侵略，保卫香港特别行政区的安全；担负防卫勤务；管理军事设施；承办有关的涉外军事事宜等防务职责"
      "香港驻军履行下列防务职责：")
    (wrongActors := ["香港特别行政区政府"])

@[legal_model] def art6NormModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 6, "1"⟩
    "全国人民代表大会常务委员会决定宣布战争状态或者因香港特别行政区内发生香港特别行政区政府不能控制的危及国家统一或者安全的动乱而决定香港特别行政区进入紧急状态时，香港驻军根据中央人民政府决定在香港特别行政区实施的全国性法律的规定履行职责。").literalModel
    "第 6 条规定战争状态或紧急状态下香港驻军依中央人民政府决定实施的全国性法律履行职责。"
    "对应 `CnLawNational.N.Constitutional.S030.i_6`。"
    [.art6Emergency]

@[legal_model] def art6NormMapping : EnumerationMapping art6NormModel :=
  art6NormModel.mapSingleExplicit
    "全国人民代表大会常务委员会决定宣布战争状态或者因香港特别行政区内发生香港特别行政区政府不能控制的危及国家统一或者安全的动乱而决定香港特别行政区进入紧急状态时，香港驻军根据中央人民政府决定在香港特别行政区实施的全国性法律的规定履行职责。"
    [.art6Emergency]

@[norm_projection] def art6NormProjection : EnumerationProjection art6NormModel :=
  EnumerationProjection.statement .duty "香港驻军"
    (art6NormMapping.decodeExact
      "根据中央人民政府决定在香港特别行政区实施的全国性法律的规定履行职责"
      "全国人民代表大会常务委员会决定宣布战争状态或者因香港特别行政区内发生香港特别行政区政府不能控制的危及国家统一或者安全的动乱而决定香港特别行政区进入紧急状态时，香港驻军根据中央人民政府决定在香港特别行政区实施的全国性法律的规定履行职责。")
    (prerequisites := ["全国人民代表大会常务委员会决定宣布战争状态或者因香港特别行政区内发生香港特别行政区政府不能控制的危及国家统一或者安全的动乱而决定香港特别行政区进入紧急状态"])
    (wrongActors := ["香港特别行政区政府"])

@[legal_model] def art8NormModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 8, "1"⟩
    "香港驻军人员对妨碍其执行职务的行为，可以依照在香港特别行政区实施的法律的规定采取措施予以制止。").literalModel
    "第 8 条赋予香港驻军人员依法制止妨碍执行职务行为的权限。"
    "对应 `CnLawNational.N.Constitutional.S030.i_9`。"
    [.art8StopObstruction]

@[legal_model] def art8NormMapping : EnumerationMapping art8NormModel :=
  art8NormModel.mapSingleExplicit
    "香港驻军人员对妨碍其执行职务的行为，可以依照在香港特别行政区实施的法律的规定采取措施予以制止。"
    [.art8StopObstruction]

@[norm_projection] def art8NormProjection : EnumerationProjection art8NormModel :=
  EnumerationProjection.statement .permission "香港驻军人员"
    (art8NormMapping.decodeExact
      "对妨碍其执行职务的行为，可以依照在香港特别行政区实施的法律的规定采取措施予以制止"
      "香港驻军人员对妨碍其执行职务的行为，可以依照在香港特别行政区实施的法律的规定采取措施予以制止。")
    (wrongActors := ["香港特别行政区执法人员"])

@[legal_model] def art9NormModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 9, "1"⟩
    "香港驻军不干预香港特别行政区的地方事务。").literalModel
    "第 9 条规定香港驻军不干预香港特别行政区的地方事务。"
    "对应 `CnLawNational.N.Constitutional.S030.i_10`。"
    [.art9NoIntervention]

@[legal_model] def art9NormMapping : EnumerationMapping art9NormModel :=
  art9NormModel.mapSingleExplicit "香港驻军不干预香港特别行政区的地方事务。" [.art9NoIntervention]

@[norm_projection] def art9NormProjection : EnumerationProjection art9NormModel :=
  EnumerationProjection.statement .prohibition "香港驻军"
    (art9NormMapping.decodeExact
      "不干预香港特别行政区的地方事务"
      "香港驻军不干预香港特别行政区的地方事务。")
    (wrongActors := ["中央人民政府"])

@[legal_model] def art10p1NormModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 10, "1"⟩
    "香港特别行政区政府应当支持香港驻军履行防务职责，保障香港驻军和香港驻军人员的合法权益。").literalModel
    "第 10 条第 1 款规定香港特别行政区政府支持驻军履行防务职责并保障合法权益之义务。"
    "对应 `CnLawNational.N.Constitutional.S030.i_11`。"
    [.art10p1Support]

@[legal_model] def art10p1NormMapping : EnumerationMapping art10p1NormModel :=
  art10p1NormModel.mapSingleExplicit
    "香港特别行政区政府应当支持香港驻军履行防务职责，保障香港驻军和香港驻军人员的合法权益。"
    [.art10p1Support]

@[norm_projection] def art10p1NormProjection : EnumerationProjection art10p1NormModel :=
  EnumerationProjection.statement .duty "香港特别行政区政府"
    (art10p1NormMapping.decodeExact
      "支持香港驻军履行防务职责，保障香港驻军和香港驻军人员的合法权益"
      "香港特别行政区政府应当支持香港驻军履行防务职责，保障香港驻军和香港驻军人员的合法权益。")
    (wrongActors := ["香港驻军"])

@[legal_model] def art10p2NormModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 10, "2"⟩
    "香港特别行政区制定政策和拟定法案，涉及香港驻军的，应当征求香港驻军的意见。").literalModel
    "第 10 条第 2 款规定香港特区制定政策和拟定法案涉及香港驻军时应当征求香港驻军意见。"
    "对应 `CnLawNational.N.Constitutional.S030.i_12`。"
    [.art10p2Consult]

@[legal_model] def art10p2NormMapping : EnumerationMapping art10p2NormModel :=
  art10p2NormModel.mapSingleExplicit
    "香港特别行政区制定政策和拟定法案，涉及香港驻军的，应当征求香港驻军的意见。"
    [.art10p2Consult]

@[norm_projection] def art10p2NormProjection : EnumerationProjection art10p2NormModel :=
  EnumerationProjection.statement .duty "香港特别行政区"
    (art10p2NormMapping.decodeExact
      "制定政策和拟定法案，涉及香港驻军的，应当征求香港驻军的意见"
      "香港特别行政区制定政策和拟定法案，涉及香港驻军的，应当征求香港驻军的意见。")
    (prerequisites := ["制定政策和拟定法案涉及香港驻军"])
    (wrongActors := ["香港驻军"])

@[legal_model] def art11NormModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 11, "1"⟩
    "香港驻军进行训练、演习等军事活动，涉及香港特别行政区公共利益的，应当事先通报香港特别行政区政府。").literalModel
    "第 11 条规定涉香港特区公共利益的军事活动应当事先通报香港特别行政区政府。"
    "对应 `CnLawNational.N.Constitutional.S030.i_13`；「事先」为法定程序时序要件。"
    [.art11PriorNotice]

@[legal_model] def art11NormMapping : EnumerationMapping art11NormModel :=
  art11NormModel.mapSingleExplicit
    "香港驻军进行训练、演习等军事活动，涉及香港特别行政区公共利益的，应当事先通报香港特别行政区政府。"
    [.art11PriorNotice]

@[norm_projection] def art11NormProjection : EnumerationProjection art11NormModel :=
  EnumerationProjection.statement .duty "香港驻军"
    (art11NormMapping.decodeExact
      "进行训练、演习等军事活动，涉及香港特别行政区公共利益的，应当事先通报香港特别行政区政府"
      "香港驻军进行训练、演习等军事活动，涉及香港特别行政区公共利益的，应当事先通报香港特别行政区政府。")
    (prerequisites := ["军事活动涉及香港特别行政区公共利益"])
    (proceduralTiming := some "事先")
    (wrongActors := ["香港特别行政区政府"])

@[legal_model] def art12p1NormModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 12, "1"⟩
    "香港驻军和香港特别行政区政府共同保护香港特别行政区内的军事设施。").literalModel
    "第 12 条第 1 款规定香港驻军与香港特区政府共同保护军事设施。"
    "对应 `CnLawNational.N.Constitutional.S030.i_14`。"
    [.art12p1Protect]

@[legal_model] def art12p1NormMapping : EnumerationMapping art12p1NormModel :=
  art12p1NormModel.mapSingleExplicit
    "香港驻军和香港特别行政区政府共同保护香港特别行政区内的军事设施。"
    [.art12p1Protect]

@[norm_projection] def art12p1NormProjection : EnumerationProjection art12p1NormModel :=
  EnumerationProjection.statement .duty "香港驻军和香港特别行政区政府"
    (art12p1NormMapping.decodeExact
      "共同保护香港特别行政区内的军事设施"
      "香港驻军和香港特别行政区政府共同保护香港特别行政区内的军事设施。")
    (wrongActors := ["中央人民政府"])

@[legal_model] def art12p2NormModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 12, "2"⟩
    "香港驻军会同香港特别行政区政府划定军事禁区。军事禁区的位置、范围由香港特别行政区政府宣布。").literalModel
    "第 12 条第 2 款规定军事禁区的会同划定及特区政府宣布程序。"
    "对应 `CnLawNational.N.Constitutional.S030.i_15`。"
    [.art12p2Delineate]

@[legal_model] def art12p2NormMapping : EnumerationMapping art12p2NormModel :=
  art12p2NormModel.mapSingleExplicit
    "香港驻军会同香港特别行政区政府划定军事禁区。军事禁区的位置、范围由香港特别行政区政府宣布。"
    [.art12p2Delineate]

@[norm_projection] def art12p2NormProjection : EnumerationProjection art12p2NormModel :=
  EnumerationProjection.statement .procedure "香港驻军会同香港特别行政区政府"
    (art12p2NormMapping.decodeExact
      "划定军事禁区；军事禁区的位置、范围由香港特别行政区政府宣布"
      "香港驻军会同香港特别行政区政府划定军事禁区。军事禁区的位置、范围由香港特别行政区政府宣布。")
    (wrongActors := ["中央军事委员会"])

@[legal_model] def art12p3NormModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 12, "3"⟩
    "香港特别行政区政府应当协助香港驻军维护军事禁区的安全。").literalModel
    "第 12 条第 3 款规定香港特区政府协助维护军事禁区安全。"
    "对应 `CnLawNational.N.Constitutional.S030.i_16`。"
    [.art12p3Assist]

@[legal_model] def art12p3NormMapping : EnumerationMapping art12p3NormModel :=
  art12p3NormModel.mapSingleExplicit
    "香港特别行政区政府应当协助香港驻军维护军事禁区的安全。"
    [.art12p3Assist]

@[norm_projection] def art12p3NormProjection : EnumerationProjection art12p3NormModel :=
  EnumerationProjection.statement .duty "香港特别行政区政府"
    (art12p3NormMapping.decodeExact
      "协助香港驻军维护军事禁区的安全"
      "香港特别行政区政府应当协助香港驻军维护军事禁区的安全。")
    (wrongActors := ["香港驻军"])

@[legal_model] def art12p4NoEntryModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 12, "4"⟩
    "香港驻军以外的人员、车辆、船舶和飞行器未经香港驻军最高指挥官或者其授权的军官批准，不得进入军事禁区。").literalModel
    "第 12 条第 4 款前句禁止未经批准的外部人员与交通工具进入军事禁区。"
    "对应 `CnLawNational.N.Constitutional.S030.i_17[0]`。"
    [.art12p4NoEntry]

@[legal_model] def art12p4NoEntryMapping : EnumerationMapping art12p4NoEntryModel :=
  art12p4NoEntryModel.mapSingleExplicit
    "香港驻军以外的人员、车辆、船舶和飞行器未经香港驻军最高指挥官或者其授权的军官批准，不得进入军事禁区。"
    [.art12p4NoEntry]

@[norm_projection] def art12p4NoEntryProjection : EnumerationProjection art12p4NoEntryModel :=
  EnumerationProjection.statement .prohibition "香港驻军以外的人员、车辆、船舶和飞行器"
    (art12p4NoEntryMapping.decodeExact
      "未经香港驻军最高指挥官或者其授权的军官批准，不得进入军事禁区"
      "香港驻军以外的人员、车辆、船舶和飞行器未经香港驻军最高指挥官或者其授权的军官批准，不得进入军事禁区。")
    (wrongActors := ["香港驻军人员"])

@[legal_model] def art12p4GuardStopModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 12, "4"⟩
    "军事禁区的警卫人员有权依法制止擅自进入军事禁区和破坏、危害军事设施的行为。").literalModel
    "第 12 条第 4 款后句赋予军事禁区警卫人员依法制止擅入与破坏行为之职权。"
    "对应 `CnLawNational.N.Constitutional.S030.i_17[1]`。"
    [.art12p4GuardStop]

@[legal_model] def art12p4GuardStopMapping : EnumerationMapping art12p4GuardStopModel :=
  art12p4GuardStopModel.mapSingleExplicit
    "军事禁区的警卫人员有权依法制止擅自进入军事禁区和破坏、危害军事设施的行为。"
    [.art12p4GuardStop]

@[norm_projection] def art12p4GuardStopProjection : EnumerationProjection art12p4GuardStopModel :=
  EnumerationProjection.statement .authority "军事禁区的警卫人员"
    (art12p4GuardStopMapping.decodeExact
      "有权依法制止擅自进入军事禁区和破坏、危害军事设施的行为"
      "军事禁区的警卫人员有权依法制止擅自进入军事禁区和破坏、危害军事设施的行为。")
    (wrongActors := ["香港特别行政区政府"])

@[legal_model] def art12p5NormModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 12, "5"⟩
    "香港驻军对军事禁区内的自然资源、文物古迹以及非军事权益，应当依照香港特别行政区的法律予以保护。").literalModel
    "第 12 条第 5 款规定香港驻军依香港特区法律保护禁区内自然资源、文物古迹及非军事权益。"
    "对应 `CnLawNational.N.Constitutional.S030.i_18`。"
    [.art12p5ProtectResources]

@[legal_model] def art12p5NormMapping : EnumerationMapping art12p5NormModel :=
  art12p5NormModel.mapSingleExplicit
    "香港驻军对军事禁区内的自然资源、文物古迹以及非军事权益，应当依照香港特别行政区的法律予以保护。"
    [.art12p5ProtectResources]

@[norm_projection] def art12p5NormProjection : EnumerationProjection art12p5NormModel :=
  EnumerationProjection.statement .duty "香港驻军"
    (art12p5NormMapping.decodeExact
      "对军事禁区内的自然资源、文物古迹以及非军事权益，应当依照香港特别行政区的法律予以保护"
      "香港驻军对军事禁区内的自然资源、文物古迹以及非军事权益，应当依照香港特别行政区的法律予以保护。")
    (wrongActors := ["香港特别行政区政府"])

@[legal_model] def art13p1ApprovalModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 13, "1"⟩
    "香港驻军的军事用地，经中央人民政府批准不再用于防务目的的，无偿交由香港特别行政区政府处理。").literalModel
    "第 13 条第 1 款前段规定中央人民政府批准香港驻军军事用地不再用于防务目的。"
    "对应 `CnLawNational.N.Constitutional.S030.i_19[0]`；映射词项严格收窄至其结构化字段真实覆盖的前段范围，不覆盖失真的后段抽取 `i_19[1]`。"
    [.art13p1Approval]

@[legal_model] def art13p1ApprovalMapping : EnumerationMapping art13p1ApprovalModel :=
  art13p1ApprovalModel.mapSingleExplicit
    "香港驻军的军事用地，经中央人民政府批准不再用于防务目的的"
    [.art13p1Approval]

@[norm_projection] def art13p1ApprovalProjection : EnumerationProjection art13p1ApprovalModel :=
  EnumerationProjection.statement .authority "中央人民政府"
    (art13p1ApprovalMapping.decodeExact
      "批准香港驻军军事用地不再用于防务目的"
      "香港驻军的军事用地，经中央人民政府批准不再用于防务目的的")
    (prerequisites := ["军事用地不再用于防务目的"])
    (wrongActors := ["香港特别行政区政府"])

/-- 第 13 条第 1 款后段逐字原文映射（上游 `i_19[1]` 将无偿移交扭曲为特区政府「无偿处理军事用地」之义务，故不加 `@[norm_projection]`）。 -/
@[legal_model] def art13p1HandoverTextModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 13, "1"⟩
    "无偿交由香港特别行政区政府处理。").literalModel
    "第 13 条第 1 款后段逐字原文映射；因上游 `i_19[1]` 存在主体与规范性质扭曲，保留未投影状态以如实暴露上游偏差。"
    "不替失真的上游抽取记录签发 `@[norm_projection]`。"
    [.art13p1HandoverText]

@[legal_model] def art13p1HandoverTextMapping : EnumerationMapping art13p1HandoverTextModel :=
  art13p1HandoverTextModel.mapSingleExplicit "无偿交由香港特别行政区政府处理。" [.art13p1HandoverText]

@[legal_model] def art13p2ApprovalModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 13, "2"⟩
    "香港特别行政区政府如需将香港驻军的部分军事用地用于公共用途，必须经中央人民政府批准；").literalModel
    "第 13 条第 2 款前句规定特区政府将部分军事用地用于公共用途须经中央人民政府批准。"
    "对应 `CnLawNational.N.Constitutional.S030.i_20[0]`。"
    [.art13p2Approval]

@[legal_model] def art13p2ApprovalMapping : EnumerationMapping art13p2ApprovalModel :=
  art13p2ApprovalModel.mapSingleExplicit
    "香港特别行政区政府如需将香港驻军的部分军事用地用于公共用途，必须经中央人民政府批准；"
    [.art13p2Approval]

@[norm_projection] def art13p2ApprovalProjection : EnumerationProjection art13p2ApprovalModel :=
  EnumerationProjection.statement .duty "香港特别行政区政府"
    (art13p2ApprovalMapping.decodeExact
      "必须经中央人民政府批准将部分军事用地用于公共用途"
      "香港特别行政区政府如需将香港驻军的部分军事用地用于公共用途，必须经中央人民政府批准；")
    (prerequisites := ["需将香港驻军的部分军事用地用于公共用途"])
    (wrongActors := ["香港驻军"])

@[legal_model] def art13p2ReplacementModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 13, "2"⟩
    "经批准的，香港特别行政区政府应当在中央人民政府同意的地点，为香港驻军重新提供军事用地和军事设施，并负担所有费用。").literalModel
    "第 13 条第 2 款后句规定经批准后特区政府须在中央同意地点重新提供军事用地与设施并负担所有费用。"
    "对应 `CnLawNational.N.Constitutional.S030.i_20[1]`。"
    [.art13p2Replacement]

@[legal_model] def art13p2ReplacementMapping : EnumerationMapping art13p2ReplacementModel :=
  art13p2ReplacementModel.mapSingleExplicit
    "经批准的，香港特别行政区政府应当在中央人民政府同意的地点，为香港驻军重新提供军事用地和军事设施，并负担所有费用。"
    [.art13p2Replacement]

@[norm_projection] def art13p2ReplacementProjection : EnumerationProjection art13p2ReplacementModel :=
  EnumerationProjection.statement .duty "香港特别行政区政府"
    (art13p2ReplacementMapping.decodeExact
      "在中央人民政府同意的地点为香港驻军重新提供军事用地和军事设施，并负担所有费用"
      "经批准的，香港特别行政区政府应当在中央人民政府同意的地点，为香港驻军重新提供军事用地和军事设施，并负担所有费用。")
    (prerequisites := ["经中央人民政府批准"])
    (quantityConstraint := some "所有费用")
    (wrongActors := ["中央人民政府"])

@[legal_model] def art14p1NormModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 14, "1"⟩
    "香港特别行政区政府根据香港特别行政区基本法的规定，在必要时可以向中央人民政府请求香港驻军协助维持社会治安和救助灾害。").literalModel
    "第 14 条第 1 款规定香港特区政府在必要时可依基本法向中央人民政府请求驻军协助维持社会治安和救助灾害。"
    "对应 `CnLawNational.N.Constitutional.S030.i_21`。"
    [.art14p1Request]

@[legal_model] def art14p1NormMapping : EnumerationMapping art14p1NormModel :=
  art14p1NormModel.mapSingleExplicit
    "香港特别行政区政府根据香港特别行政区基本法的规定，在必要时可以向中央人民政府请求香港驻军协助维持社会治安和救助灾害。"
    [.art14p1Request]

@[norm_projection] def art14p1NormProjection : EnumerationProjection art14p1NormModel :=
  EnumerationProjection.statement .permission "香港特别行政区政府"
    (art14p1NormMapping.decodeExact
      "向中央人民政府请求香港驻军协助维持社会治安和救助灾害"
      "香港特别行政区政府根据香港特别行政区基本法的规定，在必要时可以向中央人民政府请求香港驻军协助维持社会治安和救助灾害。")
    (prerequisites := ["根据香港特别行政区基本法的规定", "在必要时"])
    (proceduralTiming := some "必要时")
    (wrongActors := ["香港驻军"])

@[legal_model] def art14p2NormModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 14, "2"⟩
    "香港特别行政区政府的请求经中央人民政府批准后，香港驻军根据中央军事委员会的命令派出部队执行协助维持社会治安和救助灾害的任务，任务完成后即返回驻地。").literalModel
    "第 14 条第 2 款规定经批准后香港驻军奉中央军委命令派兵执行协助任务并在任务完成后返回驻地。"
    "对应 `CnLawNational.N.Constitutional.S030.i_22`。"
    [.art14p2Dispatch]

@[legal_model] def art14p2NormMapping : EnumerationMapping art14p2NormModel :=
  art14p2NormModel.mapSingleExplicit
    "香港特别行政区政府的请求经中央人民政府批准后，香港驻军根据中央军事委员会的命令派出部队执行协助维持社会治安和救助灾害的任务，任务完成后即返回驻地。"
    [.art14p2Dispatch]

@[norm_projection] def art14p2NormProjection : EnumerationProjection art14p2NormModel :=
  EnumerationProjection.statement .duty "香港驻军"
    (art14p2NormMapping.decodeExact
      "根据中央军事委员会的命令派出部队执行协助维持社会治安和救助灾害的任务，任务完成后即返回驻地"
      "香港特别行政区政府的请求经中央人民政府批准后，香港驻军根据中央军事委员会的命令派出部队执行协助维持社会治安和救助灾害的任务，任务完成后即返回驻地。")
    (prerequisites := ["请求经中央人民政府批准"])
    (proceduralTiming := some "任务完成后")
    (wrongActors := ["香港特别行政区政府"])

@[legal_model] def art14p3NormModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 14, "3"⟩
    "香港驻军协助维持社会治安和救助灾害时，在香港特别行政区政府的安排下，由香港驻军最高指挥官或者其授权的军官实施指挥。").literalModel
    "第 14 条第 3 款规定协助任务期间在特区政府安排下由驻军最高指挥官或其授权军官实施指挥。"
    "对应 `CnLawNational.N.Constitutional.S030.i_23`。"
    [.art14p3Command]

@[legal_model] def art14p3NormMapping : EnumerationMapping art14p3NormModel :=
  art14p3NormModel.mapSingleExplicit
    "香港驻军协助维持社会治安和救助灾害时，在香港特别行政区政府的安排下，由香港驻军最高指挥官或者其授权的军官实施指挥。"
    [.art14p3Command]

@[norm_projection] def art14p3NormProjection : EnumerationProjection art14p3NormModel :=
  EnumerationProjection.statement .procedure "香港驻军最高指挥官或者其授权的军官"
    (art14p3NormMapping.decodeExact
      "实施指挥"
      "香港驻军协助维持社会治安和救助灾害时，在香港特别行政区政府的安排下，由香港驻军最高指挥官或者其授权的军官实施指挥。")
    (prerequisites := ["在香港特别行政区政府的安排下", "协助维持社会治安和救助灾害时"])
    (wrongActors := ["香港特别行政区政府"])

@[legal_model] def art14p4NormModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 14, "4"⟩
    "香港驻军人员在协助维持社会治安和救助灾害时，行使香港特别行政区法律规定的权力。").literalModel
    "第 14 条第 4 款规定驻军人员在协助任务期间行使香港特别行政区法律规定的权力。"
    "对应 `CnLawNational.N.Constitutional.S030.i_24`。"
    [.art14p4Powers]

@[legal_model] def art14p4NormMapping : EnumerationMapping art14p4NormModel :=
  art14p4NormModel.mapSingleExplicit
    "香港驻军人员在协助维持社会治安和救助灾害时，行使香港特别行政区法律规定的权力。"
    [.art14p4Powers]

@[norm_projection] def art14p4NormProjection : EnumerationProjection art14p4NormModel :=
  EnumerationProjection.statement .authority "香港驻军人员"
    (art14p4NormMapping.decodeExact
      "行使香港特别行政区法律规定的权力"
      "香港驻军人员在协助维持社会治安和救助灾害时，行使香港特别行政区法律规定的权力。")
    (prerequisites := ["协助维持社会治安和救助灾害时"])
    (wrongActors := ["香港特别行政区政府"])

@[legal_model] def art15NormModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 15, "1"⟩
    "香港驻军和香港特别行政区政府应当建立必要的联系，协商处理与驻军有关的事宜。").literalModel
    "第 15 条规定香港驻军与香港特区政府建立必要联系并协商处理有关事宜。"
    "对应 `CnLawNational.N.Constitutional.S030.i_25`。"
    [.art15Liaison]

@[legal_model] def art15NormMapping : EnumerationMapping art15NormModel :=
  art15NormModel.mapSingleExplicit
    "香港驻军和香港特别行政区政府应当建立必要的联系，协商处理与驻军有关的事宜。"
    [.art15Liaison]

@[norm_projection] def art15NormProjection : EnumerationProjection art15NormModel :=
  EnumerationProjection.statement .duty "香港驻军和香港特别行政区政府"
    (art15NormMapping.decodeExact
      "建立必要的联系，协商处理与驻军有关的事宜"
      "香港驻军和香港特别行政区政府应当建立必要的联系，协商处理与驻军有关的事宜。")
    (wrongActors := ["中央人民政府"])

@[legal_model] def art16IntroModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 16, "1"⟩
    "香港驻军人员应当履行下列义务：").literalModel
    "第 16 条五项法定义务总起引导句。"
    "配合 `art16DutiesProjection` 对接 `CnLawNational.N.Constitutional.S030.i_26`。"
    [.art16Intro]

@[legal_model] def art16IntroMapping : EnumerationMapping art16IntroModel :=
  art16IntroModel.mapSingleExplicit "香港驻军人员应当履行下列义务：" [.art16Intro]

@[norm_projection] def art16IntroProjection : EnumerationProjection art16IntroModel :=
  { relation := .duty
    actor := "香港驻军人员"
    prerequisites := []
    introductionSuffix := some "应当履行下列义务："
    decode := art16IntroMapping.decode
    auditModelOmissions := true }

@[legal_model] def art16Item1Model : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 16, "1.1"⟩
    "（一）忠于祖国，履行职责，维护祖国的安全、荣誉和利益，维护香港的安全；").literalModel
    "第 16 条第（一）项规定忠于祖国、履行职责与维护国家和香港安全义务。"
    "对应 `CnLawNational.N.Constitutional.S030.i_26[0]`。"
    [.art16Item1]

@[legal_model] def art16Item1Mapping : EnumerationMapping art16Item1Model :=
  art16Item1Model.mapSingleExplicit
    "（一）忠于祖国，履行职责，维护祖国的安全、荣誉和利益，维护香港的安全；"
    [.art16Item1]

@[norm_projection] def art16Item1Projection : EnumerationProjection art16Item1Model :=
  EnumerationProjection.statement .duty "香港驻军人员"
    (art16Item1Mapping.decodeExact
      "忠于祖国，履行职责，维护祖国的安全、荣誉和利益，维护香港的安全"
      "（一）忠于祖国，履行职责，维护祖国的安全、荣誉和利益，维护香港的安全；")
    (wrongActors := ["香港特别行政区政府"])

@[legal_model] def art16Item2Model : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 16, "1.2"⟩
    "（二）遵守全国性的法律和香港特别行政区的法律，遵守军队的纪律；").literalModel
    "第 16 条第（二）项规定遵守全国性法律、香港特区法律及军队纪律义务。"
    "对应 `CnLawNational.N.Constitutional.S030.i_26[1]`。"
    [.art16Item2]

@[legal_model] def art16Item2Mapping : EnumerationMapping art16Item2Model :=
  art16Item2Model.mapSingleExplicit
    "（二）遵守全国性的法律和香港特别行政区的法律，遵守军队的纪律；"
    [.art16Item2]

@[norm_projection] def art16Item2Projection : EnumerationProjection art16Item2Model :=
  EnumerationProjection.statement .duty "香港驻军人员"
    (art16Item2Mapping.decodeExact
      "遵守全国性的法律和香港特别行政区的法律，遵守军队的纪律"
      "（二）遵守全国性的法律和香港特别行政区的法律，遵守军队的纪律；")
    (wrongActors := ["香港特别行政区政府"])

@[legal_model] def art16Item3Model : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 16, "1.3"⟩
    "（三）尊重香港特别行政区政权机构，尊重香港特别行政区的社会制度和生活方式；").literalModel
    "第 16 条第（三）项规定尊重香港特区政权机构、社会制度与生活方式义务。"
    "对应 `CnLawNational.N.Constitutional.S030.i_26[2]`。"
    [.art16Item3]

@[legal_model] def art16Item3Mapping : EnumerationMapping art16Item3Model :=
  art16Item3Model.mapSingleExplicit
    "（三）尊重香港特别行政区政权机构，尊重香港特别行政区的社会制度和生活方式；"
    [.art16Item3]

@[norm_projection] def art16Item3Projection : EnumerationProjection art16Item3Model :=
  EnumerationProjection.statement .duty "香港驻军人员"
    (art16Item3Mapping.decodeExact
      "尊重香港特别行政区政权机构，尊重香港特别行政区的社会制度和生活方式"
      "（三）尊重香港特别行政区政权机构，尊重香港特别行政区的社会制度和生活方式；")
    (wrongActors := ["香港特别行政区政府"])

@[legal_model] def art16Item4Model : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 16, "1.4"⟩
    "（四）爱护香港特别行政区的公共财产和香港居民及其他人的私有财产；").literalModel
    "第 16 条第（四）项规定爱护香港特区公共财产与居民及其他人的私有财产义务。"
    "对应 `CnLawNational.N.Constitutional.S030.i_26[3]`。"
    [.art16Item4]

@[legal_model] def art16Item4Mapping : EnumerationMapping art16Item4Model :=
  art16Item4Model.mapSingleExplicit
    "（四）爱护香港特别行政区的公共财产和香港居民及其他人的私有财产；"
    [.art16Item4]

@[norm_projection] def art16Item4Projection : EnumerationProjection art16Item4Model :=
  EnumerationProjection.statement .duty "香港驻军人员"
    (art16Item4Mapping.decodeExact
      "爱护香港特别行政区的公共财产和香港居民及其他人的私有财产"
      "（四）爱护香港特别行政区的公共财产和香港居民及其他人的私有财产；")
    (wrongActors := ["香港特别行政区政府"])

@[legal_model] def art16Item5Model : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 16, "1.5"⟩
    "（五）遵守社会公德，讲究文明礼貌。").literalModel
    "第 16 条第（五）项规定遵守社会公德、讲究文明礼貌义务。"
    "对应 `CnLawNational.N.Constitutional.S030.i_26[4]`。"
    [.art16Item5]

@[legal_model] def art16Item5Mapping : EnumerationMapping art16Item5Model :=
  art16Item5Model.mapSingleExplicit
    "（五）遵守社会公德，讲究文明礼貌。"
    [.art16Item5]

@[norm_projection] def art16Item5Projection : EnumerationProjection art16Item5Model :=
  EnumerationProjection.statement .duty "香港驻军人员"
    (art16Item5Mapping.decodeExact
      "遵守社会公德，讲究文明礼貌"
      "（五）遵守社会公德，讲究文明礼貌。")
    (wrongActors := ["香港特别行政区政府"])

@[legal_model] def art17NormModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 17, "1"⟩
    "香港驻军人员不得参加香港的政治组织、宗教组织和社会团体。").literalModel
    "第 17 条禁止香港驻军人员参加香港的政治组织、宗教组织和社会团体。"
    "对应 `CnLawNational.N.Constitutional.S030.i_27`。"
    [.art17NoOrgMembership]

@[legal_model] def art17NormMapping : EnumerationMapping art17NormModel :=
  art17NormModel.mapSingleExplicit
    "香港驻军人员不得参加香港的政治组织、宗教组织和社会团体。"
    [.art17NoOrgMembership]

@[norm_projection] def art17NormProjection : EnumerationProjection art17NormModel :=
  EnumerationProjection.statement .prohibition "香港驻军人员"
    (art17NormMapping.decodeExact
      "参加香港的政治组织、宗教组织和社会团体"
      "香港驻军人员不得参加香港的政治组织、宗教组织和社会团体。")
    (wrongActors := ["香港特别行政区政府"])

@[legal_model] def art18ProfitNormModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 18, "1"⟩
    "香港驻军和香港驻军人员不得以任何形式从事营利性经营活动。").literalModel
    "第 18 条前句禁止香港驻军和香港驻军人员以任何形式从事营利性经营活动。"
    "对应 `CnLawNational.N.Constitutional.S030.i_28[0]`。"
    [.art18ProfitProhibition]

@[legal_model] def art18ProfitNormMapping : EnumerationMapping art18ProfitNormModel :=
  art18ProfitNormModel.mapSingleExplicit
    "香港驻军和香港驻军人员不得以任何形式从事营利性经营活动。"
    [.art18ProfitProhibition]

@[norm_projection] def art18ProfitNormProjection : EnumerationProjection art18ProfitNormModel :=
  EnumerationProjection.statement .prohibition "香港驻军和香港驻军人员"
    (art18ProfitNormMapping.decodeExact
      "以任何形式从事营利性经营活动"
      "香港驻军和香港驻军人员不得以任何形式从事营利性经营活动。")
    (wrongActors := ["香港特别行政区政府"])

@[legal_model] def art18IncompatibleNormModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 18, "1"⟩
    "香港驻军人员并不得从事与军人职责不相称的其他任何活动。").literalModel
    "第 18 条后句禁止香港驻军人员从事与军人职责不相称的其他任何活动。"
    "对应 `CnLawNational.N.Constitutional.S030.i_28[1]`。"
    [.art18IncompatibleProhibition]

@[legal_model] def art18IncompatibleNormMapping : EnumerationMapping art18IncompatibleNormModel :=
  art18IncompatibleNormModel.mapSingleExplicit
    "香港驻军人员并不得从事与军人职责不相称的其他任何活动。"
    [.art18IncompatibleProhibition]

@[norm_projection] def art18IncompatibleNormProjection : EnumerationProjection art18IncompatibleNormModel :=
  EnumerationProjection.statement .prohibition "香港驻军人员"
    (art18IncompatibleNormMapping.decodeExact
      "从事与军人职责不相称的其他任何活动"
      "香港驻军人员并不得从事与军人职责不相称的其他任何活动。")
    (wrongActors := ["香港驻军"])

@[legal_model] def art19p1NormModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 19, "1"⟩
    "香港驻军人员违反全国性的法律和香港特别行政区的法律的，依法追究法律责任。").literalModel
    "第 19 条第 1 款规定驻军人员违反全国性法律和香港特区法律依法追究法律责任。"
    "对应 `CnLawNational.N.Constitutional.S030.i_29`。"
    [.art19p1LegalLiability]

@[legal_model] def art19p1NormMapping : EnumerationMapping art19p1NormModel :=
  art19p1NormModel.mapSingleExplicit
    "香港驻军人员违反全国性的法律和香港特别行政区的法律的，依法追究法律责任。"
    [.art19p1LegalLiability]

@[norm_projection] def art19p1NormProjection : EnumerationProjection art19p1NormModel :=
  EnumerationProjection.statement .penalty "香港驻军人员"
    (art19p1NormMapping.decodeExact
      "依法追究法律责任"
      "香港驻军人员违反全国性的法律和香港特别行政区的法律的，依法追究法律责任。")
    (prerequisites := ["违反全国性的法律和香港特别行政区的法律"])
    (wrongActors := ["香港特别行政区政府"])

@[legal_model] def art19p2NormModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 19, "2"⟩
    "香港驻军人员违反军队纪律的，给予纪律处分。").literalModel
    "第 19 条第 2 款规定驻军人员违反军队纪律给予纪律处分。"
    "对应 `CnLawNational.N.Constitutional.S030.i_30`。"
    [.art19p2Discipline]

@[legal_model] def art19p2NormMapping : EnumerationMapping art19p2NormModel :=
  art19p2NormModel.mapSingleExplicit
    "香港驻军人员违反军队纪律的，给予纪律处分。"
    [.art19p2Discipline]

@[norm_projection] def art19p2NormProjection : EnumerationProjection art19p2NormModel :=
  EnumerationProjection.statement .penalty "香港驻军人员"
    (art19p2NormMapping.decodeExact
      "给予纪律处分"
      "香港驻军人员违反军队纪律的，给予纪律处分。")
    (prerequisites := ["违反军队纪律"])
    (wrongActors := ["香港特别行政区政府"])

@[legal_model] def art28NormModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 28, "1"⟩
    "军事司法机关可以与香港特别行政区法院和有关执法机关通过协商进行司法方面的联系和相互提供协助。").literalModel
    "第 28 条规定军事司法机关可与香港特区法院及有关执法机关协商进行司法联系和相互协助。"
    "对应 `CnLawNational.N.Constitutional.S030.i_41`。"
    [.art28JudicialAssistance]

@[legal_model] def art28NormMapping : EnumerationMapping art28NormModel :=
  art28NormModel.mapSingleExplicit
    "军事司法机关可以与香港特别行政区法院和有关执法机关通过协商进行司法方面的联系和相互提供协助。"
    [.art28JudicialAssistance]

@[norm_projection] def art28NormProjection : EnumerationProjection art28NormModel :=
  EnumerationProjection.statement .permission "军事司法机关"
    (art28NormMapping.decodeExact
      "可以与香港特别行政区法院和有关执法机关通过协商进行司法方面的联系和相互提供协助"
      "军事司法机关可以与香港特别行政区法院和有关执法机关通过协商进行司法方面的联系和相互提供协助。")
    (wrongActors := ["中央人民政府"])

@[legal_model] def art29NormModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 29, "1"⟩
    "本法的解释权属于全国人民代表大会常务委员会。").literalModel
    "第 29 条规定本法解释权属于全国人民代表大会常务委员会。"
    "对应 `CnLawNational.N.Constitutional.S030.i_42`。"
    [.art29Interpretation]

@[legal_model] def art29NormMapping : EnumerationMapping art29NormModel :=
  art29NormModel.mapSingleExplicit "本法的解释权属于全国人民代表大会常务委员会。" [.art29Interpretation]

@[norm_projection] def art29NormProjection : EnumerationProjection art29NormModel :=
  EnumerationProjection.statement .authority "全国人民代表大会常务委员会"
    (art29NormMapping.decodeExact
      "本法的解释权属于全国人民代表大会常务委员会"
      "本法的解释权属于全国人民代表大会常务委员会。")
    (wrongActors := ["香港特别行政区政府"])

@[legal_model] def art30NormModel : LegalModel (List DutiesNormClause) :=
  (SourceText.mk ⟨.registered "cn_02_030", "1996-12-30", .ordinary 30, "1"⟩
    "本法自1997年7月1日起施行。").literalModel
    "第 30 条规定本法自 1997 年 7 月 1 日起施行。"
    "对应 `CnLawNational.N.Constitutional.S030.i_43`。"
    [.art30Effective]

@[legal_model] def art30NormMapping : EnumerationMapping art30NormModel :=
  art30NormModel.mapSingleExplicit "本法自1997年7月1日起施行。" [.art30Effective]

@[norm_projection] def art30NormProjection : EnumerationProjection art30NormModel :=
  EnumerationProjection.statement .effect "本法"
    (art30NormMapping.decodeExact "自1997年7月1日起施行" "本法自1997年7月1日起施行。")
    (proceduralTiming := some "1997年7月1日")
    (wrongActors := ["香港驻军"])

end CnLaw.Semantics.Constitutional.HongKongGarrison.DutiesAndRelations
