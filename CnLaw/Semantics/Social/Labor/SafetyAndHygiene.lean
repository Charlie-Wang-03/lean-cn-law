import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Social.WorkerSafeguards.WorkplaceRights
import CnLaw.Semantics.Social.WorkplaceSafety.SiteProtection

/-!
# 劳动安全卫生：制度、设施、防护、特种作业、操作规程与统计报告处理（劳动法第 52–57 条）

**法源与版别**：《中华人民共和国劳动法》第六章「劳动安全卫生」第 52、53、54、55、56、57 条，
版别键 `2018-12-29`（2018 年 12 月 29 日修正版）。固定全文见 `corpus/labor_law.md`。

**已建模条款与阅读导航**：
- 第 52 条：用人单位五项劳动安全卫生职责（制度建立健全、规程标准执行、安全教育、事故预防、
  职业危害减少）的整体合规判断与明确未履行项计数；
- 第 53 条：款 1 劳动安全卫生设施国家标准义务与款 2 新建、改建、扩建工程「三同时」义务分层，
  区分「不适用豁免」与「三同时事实已落实」；
- 第 54 条：面向全体劳动者的一般安全条件与防护用品义务，同仅面向从事有职业危害作业劳动者的
  定期健康检查义务严格区分人群条件；
- 第 55 条：从事特种作业劳动者的专门培训与特种作业资格「双要件」及义务适用人群边界；
- 第 56 条：款 1 遵守安全操作规程义务与款 2 拒绝执行权、批评检举控告权分离；拒绝事由按并列
  可选择对象作析取处理，批评检举控告权不以「管理人员违章指挥/强令冒险」为前提；
- 第 57 条：国家层面统计报告处理制度建设与具体个案（伤亡事故或职业病状况任一触发）统计、报告、
  依法处理职责分层，并显式纳入原文「依法」方式要求。

**计量口径**：事实与义务履行状态统一采用内核三态 `FactStatus`（成立 / 否定 / 待核），合取析取按
强克莱尼逻辑（明确否定主导合取，明确成立主导析取；待核不被自动当作否定）；第 52 条未履行计数
只统计 `.negated` 项数（非负整数 `Nat`），待核项不计入否定数。

**模型边界**：只评估外部已认定的事实与履行输入，不代替有权机关认定「国家规定的标准」具体内容、
「特种作业」目录范围、「必要」防护用品范围、「违章指挥」与「强令冒险作业」的事实认定、「依法」
程序细节及事故责任归属。「义务合规」表示相应义务在已给事实下未被违反（义务不适用或已履行），
不表示免除举证责任或行政/司法程序要求。
-/

namespace CnLaw.Semantics.SafetyAndHygiene

open CnLaw.LawSource CnLaw.Interpretation CnLaw.LegalModel
open CnLaw.Organization (FactStatus)

/-! ## 第 52 条：用人单位五项劳动安全卫生职责与明确未履行计数 -/

/-- 第 52 条事实输入：五项法定义务事项的履行状态分别由外部核定。 -/
@[legal_model]
structure Art52Facts where
  institutionDutyMet : FactStatus
  standardDutyMet : FactStatus
  educationDutyMet : FactStatus
  accidentPreventionDutyMet : FactStatus
  hazardReductionDutyMet : FactStatus
  deriving Repr, DecidableEq

/-- 第 52 条五项义务履行状态列表（与原文并列职责顺序一致）。 -/
@[legal_model]
def art52DutyItems (f : Art52Facts) : List FactStatus :=
  [f.institutionDutyMet, f.standardDutyMet, f.educationDutyMet,
   f.accidentPreventionDutyMet, f.hazardReductionDutyMet]

/-- 统计列表中明确为否定状态的项数；待核项不计入否定。 -/
@[legal_auxiliary "统计五项义务履行状态中明确否定（未履行）的项数，不把待核项计为否定。"]
def countNegated : List FactStatus → Nat
  | [] => 0
  | .negated :: xs => countNegated xs + 1
  | _ :: xs => countNegated xs

/-- 第 52 条整体义务合规状态：五项职责履行均成立方成立，任一明确未履行即不成立。 -/
@[legal_model]
def art52OverallCompliance (f : Art52Facts) : FactStatus :=
  f.institutionDutyMet.and (f.standardDutyMet.and (f.educationDutyMet.and
    (f.accidentPreventionDutyMet.and f.hazardReductionDutyMet)))

/-- 第 52 条组合评估：第 1 分量为整体合规状态，第 2 分量为明确未履行项计数。 -/
@[legal_model]
def art52Assess (f : Art52Facts) : FactStatus × Nat :=
  (art52OverallCompliance f, countNegated (art52DutyItems f))

@[legal_model] def art52Model : LegalModel (Art52Facts → FactStatus × Nat) :=
  ⟨{ source := SourceText.inEdition ⟨"cn_06_010", "2018-12-29"⟩ (.ordinary 52) "1"
       "用人单位必须建立、健全劳动安全卫生制度，严格执行国家劳动安全卫生规程和标准，对劳动者进行劳动安全卫生教育，防止劳动过程中的事故，减少职业危害。"
     methods := [.literal]
     conclusion := "用人单位须同时履行制度、规程标准、教育、事故预防与职业危害减少五项职责；任一明确未履行则整体不合规。"
     scopeNote := "评估五项义务履行状态的整体合规与明确未履行计数；「防止事故、减少职业危害」作为预防与减害义务建模，不把事故发生本身直接等同于未履行。"
     externalFacts := ["五项制度与行为是否建立、执行、实施及事故预防与减害义务是否尽到由外部依法认定。"] },
   art52Assess⟩

theorem art52_compliant_established_iff (f : Art52Facts) :
    (art52Assess f).1 = .established ↔
      (f.institutionDutyMet = .established ∧ f.standardDutyMet = .established ∧
        f.educationDutyMet = .established ∧ f.accidentPreventionDutyMet = .established ∧
        f.hazardReductionDutyMet = .established) := by
  rcases f with ⟨a, b, c, d, e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art52_compliant_negated_iff (f : Art52Facts) :
    (art52Assess f).1 = .negated ↔
      (f.institutionDutyMet = .negated ∨ f.standardDutyMet = .negated ∨
        f.educationDutyMet = .negated ∨ f.accidentPreventionDutyMet = .negated ∨
        f.hazardReductionDutyMet = .negated) := by
  rcases f with ⟨a, b, c, d, e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art52_negated_count_zero_iff (f : Art52Facts) :
    (art52Assess f).2 = 0 ↔
      (f.institutionDutyMet ≠ .negated ∧ f.standardDutyMet ≠ .negated ∧
        f.educationDutyMet ≠ .negated ∧ f.accidentPreventionDutyMet ≠ .negated ∧
        f.hazardReductionDutyMet ≠ .negated) := by
  rcases f with ⟨a, b, c, d, e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art52_pending_not_counted_as_negated :
    art52Assess ⟨.undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩ =
      (.undetermined, 0) := by decide

theorem art52_one_negation_dominates_pending :
    art52Assess ⟨.established, .negated, .undetermined, .established, .established⟩ =
      (.negated, 1) := by decide

/-- 规程标准未执行、安全教育待核时，明确未履行数只计入规程标准及其他已否定项。 -/
theorem art52_standards_negated_education_pending (build prevent reduce : FactStatus) :
    art52Model.expected ⟨build, .negated, .undetermined, prevent, reduce⟩ =
      (.negated, 1 + (if build = .negated then 1 else 0) +
        (if prevent = .negated then 1 else 0) + (if reduce = .negated then 1 else 0)) := by
  cases build <;> cases prevent <;> cases reduce <;> decide

theorem art52_all_met_iff (f : Art52Facts) :
    ((art52Assess f).1 = .established ↔
      (f.institutionDutyMet = .established ∧ f.standardDutyMet = .established ∧
        f.educationDutyMet = .established ∧ f.accidentPreventionDutyMet = .established ∧
        f.hazardReductionDutyMet = .established)) ∧
    ((art52Assess f).2 = 0 ↔
      (f.institutionDutyMet ≠ .negated ∧ f.standardDutyMet ≠ .negated ∧
        f.educationDutyMet ≠ .negated ∧ f.accidentPreventionDutyMet ≠ .negated ∧
        f.hazardReductionDutyMet ≠ .negated)) :=
  ⟨art52_compliant_established_iff f, art52_negated_count_zero_iff f⟩

/-! ## 第 53 条：设施国家标准义务与「三同时」义务分层 -/

/-- 第 53 条事实输入：款 1 设施达标履行状态与款 2 适用范围及「三同时」三项落实状态。 -/
@[legal_model]
structure Art53Facts where
  facilityMeetsStandard : FactStatus
  newOrAlterOrExpand : FactStatus
  simultDesign : FactStatus
  simultConstruction : FactStatus
  simultUse : FactStatus
  deriving Repr, DecidableEq

/-- 三同时事实落实状态：设计、施工、投入生产和使用三项均落实方成立。 -/
@[legal_model]
def art53ThreeSimultMet (f : Art53Facts) : FactStatus :=
  f.simultDesign.and (f.simultConstruction.and f.simultUse)

/-- 款 2 三同时义务合规：非新建、改建、扩建工程不负本款特定义务（合规）；属于适用范围时须三同时全部落实。 -/
@[legal_model]
def art53ThreeSimultCompliance (f : Art53Facts) : FactStatus :=
  f.newOrAlterOrExpand.not.or (art53ThreeSimultMet f)

/-- 第 53 条组合评估：第 1 分量为款 1 设施标准符合状态，第 2 分量为款 2 义务合规状态，
第 3 分量为三同时事实落实状态（不以适用范围为前提而自动置真）。 -/
@[legal_model]
def art53Assess (f : Art53Facts) : FactStatus × FactStatus × FactStatus :=
  (f.facilityMeetsStandard, art53ThreeSimultCompliance f, art53ThreeSimultMet f)

@[legal_model] def art53Model : LegalModel (Art53Facts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := SourceText.inEdition ⟨"cn_06_010", "2018-12-29"⟩ (.ordinary 53) "2"
       "新建、改建、扩建工程的劳动安全卫生设施必须与主体工程同时设计、同时施工、同时投入生产和使用。"
     methods := [.literal, .systematic]
     conclusion := "劳动安全卫生设施须符合国家标准；新建、改建、扩建工程还须同时设计、同时施工、同时投入生产和使用。"
     scopeNote := "款1设施标准义务不以工程类型为前提；款2三同时义务仅适用于新建、改建、扩建工程；三同时事实状态与义务适用性分开输出。"
     supporting := [⟨SourceText.inEdition ⟨"cn_06_010", "2018-12-29"⟩ (.ordinary 53) "1"
       "劳动安全卫生设施必须符合国家规定的标准。", .relatedProvision, "第53条第1款设施国家标准义务。"⟩]
     externalFacts := ["设施是否符合国家规定标准、工程是否属于新建改扩建及三项同时节点是否落实由外部认定。"] },
   art53Assess⟩

theorem art53_facility_standard_iff (f : Art53Facts) :
    (art53Assess f).1 = .established ↔ f.facilityMeetsStandard = .established := by
  rcases f with ⟨a, b, c, d, e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art53_three_simult_met_established_iff (f : Art53Facts) :
    (art53Assess f).2.2 = .established ↔
      (f.simultDesign = .established ∧ f.simultConstruction = .established ∧
        f.simultUse = .established) := by
  rcases f with ⟨a, b, c, d, e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art53_three_simult_met_negated_iff (f : Art53Facts) :
    (art53Assess f).2.2 = .negated ↔
      (f.simultDesign = .negated ∨ f.simultConstruction = .negated ∨
        f.simultUse = .negated) := by
  rcases f with ⟨a, b, c, d, e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art53_three_simult_compliance_established_iff (f : Art53Facts) :
    (art53Assess f).2.1 = .established ↔
      (f.newOrAlterOrExpand = .negated ∨
        (f.simultDesign = .established ∧ f.simultConstruction = .established ∧
          f.simultUse = .established)) := by
  rcases f with ⟨a, b, c, d, e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art53_three_simult_compliance_negated_iff (f : Art53Facts) :
    (art53Assess f).2.1 = .negated ↔
      (f.newOrAlterOrExpand = .established ∧
        (f.simultDesign = .negated ∨ f.simultConstruction = .negated ∨
          f.simultUse = .negated)) := by
  rcases f with ⟨a, b, c, d, e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art53_exempt_not_equal_to_three_simult_fact :
    art53Assess ⟨.established, .negated, .negated, .negated, .negated⟩ =
      (.established, .established, .negated) := by decide

theorem art53_missing_use_fails_both :
    art53Assess ⟨.established, .established, .established, .established, .negated⟩ =
      (.established, .negated, .negated) := by decide

theorem art53_all_obligations_iff (f : Art53Facts) :
    ((art53Assess f).1 = .established ↔ f.facilityMeetsStandard = .established) ∧
    ((art53Assess f).2.1 = .established ↔
      (f.newOrAlterOrExpand = .negated ∨
        (f.simultDesign = .established ∧ f.simultConstruction = .established ∧
          f.simultUse = .established))) ∧
    ((art53Assess f).2.2 = .established ↔
      (f.simultDesign = .established ∧ f.simultConstruction = .established ∧
        f.simultUse = .established)) :=
  ⟨art53_facility_standard_iff f, art53_three_simult_compliance_established_iff f,
   art53_three_simult_met_established_iff f⟩

/-! ## 第 54 条：一般防护义务与职业危害定期体检义务人群区分 -/

/-- 第 54 条事实输入：前两项面向全体劳动者，后两项刻画职业危害岗位人群条件与定期体检履行。 -/
@[legal_model]
structure Art54Facts where
  conditionsProvided : FactStatus
  protectiveGearProvided : FactStatus
  occupationalHazardExposure : FactStatus
  periodicHealthCheckDone : FactStatus
  deriving Repr, DecidableEq

/-- 一般劳动安全条件与防护用品义务合规：两项均提供方成立。 -/
@[legal_model]
def art54GeneralProtectionCompliance (f : Art54Facts) : FactStatus :=
  f.conditionsProvided.and f.protectiveGearProvided

/-- 定期健康检查义务合规：非从事有职业危害作业者不触发本句特定义务；从事者须已定期健康检查。 -/
@[legal_model]
def art54HealthCheckCompliance (f : Art54Facts) : FactStatus :=
  f.occupationalHazardExposure.not.or f.periodicHealthCheckDone

@[legal_model]
def art54Assess (f : Art54Facts) : FactStatus × FactStatus :=
  (art54GeneralProtectionCompliance f, art54HealthCheckCompliance f)

@[legal_model] def art54Model : LegalModel (Art54Facts → FactStatus × FactStatus) :=
  ⟨{ source := SourceText.inEdition ⟨"cn_06_010", "2018-12-29"⟩ (.ordinary 54) "1"
       "用人单位必须为劳动者提供符合国家规定的劳动安全卫生条件和必要的劳动防护用品，对从事有职业危害作业的劳动者应当定期进行健康检查。"
     methods := [.literal]
     conclusion := "用人单位对所有劳动者均须提供合规安全条件与必要防护用品；对从事有职业危害作业的劳动者还须定期健康检查。"
     scopeNote := "第1分量为一般防护义务合规，第2分量为职业危害岗位定期体检义务合规；「定期」属体检履行周期要求，已作为输入事实口径说明。"
     externalFacts := ["国家规定劳动安全卫生条件标准、防护用品必要性、岗位是否有职业危害及健康检查是否按周期实施由外部认定。"] },
   art54Assess⟩

theorem art54_general_compliance_established_iff (f : Art54Facts) :
    (art54Assess f).1 = .established ↔
      (f.conditionsProvided = .established ∧ f.protectiveGearProvided = .established) := by
  rcases f with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art54_general_compliance_negated_iff (f : Art54Facts) :
    (art54Assess f).1 = .negated ↔
      (f.conditionsProvided = .negated ∨ f.protectiveGearProvided = .negated) := by
  rcases f with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art54_healthcheck_compliance_established_iff (f : Art54Facts) :
    (art54Assess f).2 = .established ↔
      (f.occupationalHazardExposure = .negated ∨ f.periodicHealthCheckDone = .established) := by
  rcases f with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art54_healthcheck_compliance_negated_iff (f : Art54Facts) :
    (art54Assess f).2 = .negated ↔
      (f.occupationalHazardExposure = .established ∧ f.periodicHealthCheckDone = .negated) := by
  rcases f with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art54_hazard_not_required_for_general_protection :
    art54Assess ⟨.established, .negated, .negated, .negated⟩ = (.negated, .established) := by decide

theorem art54_gear_does_not_replace_healthcheck :
    art54Assess ⟨.established, .established, .established, .negated⟩ = (.established, .negated) := by decide

theorem art54_healthcheck_pending_fail_closed :
    art54Assess ⟨.established, .established, .undetermined, .negated⟩ =
      (.established, .undetermined) := by decide

theorem art54_duties_established_iff (f : Art54Facts) :
    ((art54Assess f).1 = .established ↔
      (f.conditionsProvided = .established ∧ f.protectiveGearProvided = .established)) ∧
    ((art54Assess f).2 = .established ↔
      (f.occupationalHazardExposure = .negated ∨ f.periodicHealthCheckDone = .established)) :=
  ⟨art54_general_compliance_established_iff f, art54_healthcheck_compliance_established_iff f⟩

/-! ## 第 55 条：特种作业专门培训与资格双要件 -/

/-- 第 55 条事实输入：是否从事特种作业、是否经专门培训、是否取得特种作业资格。 -/
@[legal_model]
structure Art55Facts where
  specialOperationWork : FactStatus
  specialTrainingCompleted : FactStatus
  qualificationObtained : FactStatus
  deriving Repr, DecidableEq

/-- 专门培训与特种作业资格双要件均满足（强克莱尼合取）。 -/
@[legal_model]
def art55BothRequirementsMet (f : Art55Facts) : FactStatus :=
  f.specialTrainingCompleted.and f.qualificationObtained

/-- 第 55 条义务合规：非从事特种作业者不属本条特定义务人群；从事者须培训与资格兼备。 -/
@[legal_model]
def art55QualificationDutyCompliance (f : Art55Facts) : FactStatus :=
  f.specialOperationWork.not.or (art55BothRequirementsMet f)

@[legal_model]
def art55Assess (f : Art55Facts) : FactStatus × FactStatus :=
  (art55BothRequirementsMet f, art55QualificationDutyCompliance f)

@[legal_model] def art55Model : LegalModel (Art55Facts → FactStatus × FactStatus) :=
  ⟨{ source := SourceText.inEdition ⟨"cn_06_010", "2018-12-29"⟩ (.ordinary 55) "1"
       "从事特种作业的劳动者必须经过专门培训并取得特种作业资格。"
     methods := [.literal]
     conclusion := "从事特种作业的劳动者必须同时满足经过专门培训与取得特种作业资格两项要求。"
     scopeNote := "第1分量为培训与资格双要件满足状态，第2分量为第55条义务合规状态；资格许可目录与证书真伪外部核定。"
     externalFacts := ["岗位是否属特种作业目录、是否完成专门培训及是否取得有效特种作业资格由外部认定。"] },
   art55Assess⟩

theorem art55_both_met_established_iff (f : Art55Facts) :
    (art55Assess f).1 = .established ↔
      (f.specialTrainingCompleted = .established ∧ f.qualificationObtained = .established) := by
  rcases f with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem art55_both_met_negated_iff (f : Art55Facts) :
    (art55Assess f).1 = .negated ↔
      (f.specialTrainingCompleted = .negated ∨ f.qualificationObtained = .negated) := by
  rcases f with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem art55_compliance_established_iff (f : Art55Facts) :
    (art55Assess f).2 = .established ↔
      (f.specialOperationWork = .negated ∨
        (f.specialTrainingCompleted = .established ∧ f.qualificationObtained = .established)) := by
  rcases f with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem art55_compliance_negated_iff (f : Art55Facts) :
    (art55Assess f).2 = .negated ↔
      (f.specialOperationWork = .established ∧
        (f.specialTrainingCompleted = .negated ∨ f.qualificationObtained = .negated)) := by
  rcases f with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem art55_training_without_qualification_fails :
    art55Assess ⟨.established, .established, .negated⟩ = (.negated, .negated) := by decide

theorem art55_qualification_without_training_fails :
    art55Assess ⟨.established, .negated, .established⟩ = (.negated, .negated) := by decide

theorem art55_both_iff (f : Art55Facts) :
    ((art55Assess f).1 = .established ↔
      (f.specialTrainingCompleted = .established ∧ f.qualificationObtained = .established)) ∧
    ((art55Assess f).2 = .established ↔
      (f.specialOperationWork = .negated ∨
        (f.specialTrainingCompleted = .established ∧ f.qualificationObtained = .established))) :=
  ⟨art55_both_met_established_iff f, art55_compliance_established_iff f⟩

/-! ## 第 56 条：遵守规程义务与拒绝执行权、批评检举控告权分离 -/

/-- 第 56 条事实输入：款 1 劳动过程与遵规履行事实；款 2 管理人员主体限定、两类拒绝事由及危害行为。 -/
@[legal_model]
structure Art56Facts where
  inLaborProcess : FactStatus
  followsSafetyRules : FactStatus
  byEmployerManager : FactStatus
  illegalCommand : FactStatus
  forcedRiskyWork : FactStatus
  lifeHealthEndangeringAct : FactStatus
  deriving Repr, DecidableEq

/-- 第 56 条组合输出。 -/
@[legal_model]
structure Art56Result where
  ruleCompliance : FactStatus
  refuseExecutionRight : FactStatus
  criticizeReportAccuseRight : FactStatus
  deriving Repr, DecidableEq

/-- 款 1 遵守安全操作规程义务合规：劳动过程中须遵守，非劳动过程不触发本款特定义务。 -/
@[legal_model]
def art56RuleCompliance (f : Art56Facts) : FactStatus :=
  f.inLaborProcess.not.or f.followsSafetyRules

/-- 款 2 拒绝执行权发生：用人单位管理人员实施违章指挥或强令冒险作业（两类事由任一成立即可）。 -/
@[legal_model]
def art56RefuseExecutionRight (f : Art56Facts) : FactStatus :=
  f.byEmployerManager.and (f.illegalCommand.or f.forcedRiskyWork)

/-- 款 2 批评、检举和控告权发生：存在危害生命安全和身体健康的行为（原文未限定须为管理人员作出或构成违章指挥）。 -/
@[legal_model]
def art56CriticizeRight (f : Art56Facts) : FactStatus :=
  f.lifeHealthEndangeringAct

@[legal_model]
def art56Assess (f : Art56Facts) : Art56Result :=
  ⟨art56RuleCompliance f, art56RefuseExecutionRight f, art56CriticizeRight f⟩

@[legal_model] def art56Model : LegalModel (Art56Facts → Art56Result) :=
  ⟨{ source := SourceText.inEdition ⟨"cn_06_010", "2018-12-29"⟩ (.ordinary 56) "2"
       "劳动者对用人单位管理人员违章指挥、强令冒险作业，有权拒绝执行；对危害生命安全和身体健康的行为，有权提出批评、检举和控告。"
     methods := [.literal, .systematic]
     conclusion := "劳动者在劳动过程中须遵守安全操作规程；对管理人员违章指挥、强令冒险作业有权拒绝执行，对危害生命安全和身体健康行为有权批评、检举、控告。"
     scopeNote := "款2顿号并列事由按可选择拒绝对象作析取理解（任一成立即生拒绝权）；批评检举控告权对象范围宽于拒绝执行权；款1『在劳动过程中』不附加为款2权利前提。"
     assumptions := ["第56条第2款『违章指挥、强令冒险作业』为并列可选择的事由，任一成立即可拒绝执行。"]
     supporting := [⟨SourceText.inEdition ⟨"cn_06_010", "2018-12-29"⟩ (.ordinary 56) "1"
       "劳动者在劳动过程中必须严格遵守安全操作规程。", .relatedProvision, "第56条第1款劳动者遵守规程义务。"⟩]
     externalFacts := ["是否属管理人员行为、是否构成违章指挥或强令冒险作业、行为是否危害生命安全和身体健康由外部认定。"] },
   art56Assess⟩

theorem art56_rule_compliance_established_iff (f : Art56Facts) :
    (art56Assess f).ruleCompliance = .established ↔
      (f.inLaborProcess = .negated ∨ f.followsSafetyRules = .established) := by
  rcases f with ⟨a, b, c, d, e, g⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> decide

/-- 适用事实待核且履行未获确认，或者已经适用而履行待核。两种情形互斥。 -/
@[legal_auxiliary "三态逻辑中条件未定或履行未定的真值表，具体适用和履行事实由各条模型给出。"] private theorem duty_pending_iff (trigger performed : FactStatus) :
    trigger.not.or performed = .undetermined ↔
      (trigger = .undetermined ∧ performed ≠ .established) ∨
      (trigger = .established ∧ performed = .undetermined) := by
  cases trigger <;> cases performed <;> decide

/-- 仅在确认处于劳动过程中且确认未遵守安全操作规程时，本款合规才被否定。 -/
theorem art56_rule_compliance_negated_iff (f : Art56Facts) :
    (art56Assess f).ruleCompliance = .negated ↔
      f.inLaborProcess = .established ∧ f.followsSafetyRules = .negated := by
  simp only [art56Assess, art56RuleCompliance, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff]

theorem art56_rule_compliance_undetermined_iff (f : Art56Facts) :
    (art56Assess f).ruleCompliance = .undetermined ↔
      (f.inLaborProcess = .undetermined ∧ f.followsSafetyRules ≠ .established) ∨
      (f.inLaborProcess = .established ∧ f.followsSafetyRules = .undetermined) :=
  duty_pending_iff f.inLaborProcess f.followsSafetyRules

theorem art56_refuse_established_iff (f : Art56Facts) :
    (art56Assess f).refuseExecutionRight = .established ↔
      (f.byEmployerManager = .established ∧
        (f.illegalCommand = .established ∨ f.forcedRiskyWork = .established)) := by
  rcases f with ⟨a, b, c, d, e, g⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> decide

theorem art56_refuse_negated_iff (f : Art56Facts) :
    (art56Assess f).refuseExecutionRight = .negated ↔
      (f.byEmployerManager = .negated ∨
        (f.illegalCommand = .negated ∧ f.forcedRiskyWork = .negated)) := by
  rcases f with ⟨a, b, c, d, e, g⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> decide

theorem art56_criticize_established_iff (f : Art56Facts) :
    (art56Assess f).criticizeReportAccuseRight = .established ↔
      f.lifeHealthEndangeringAct = .established := by
  rcases f with ⟨a, b, c, d, e, g⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> decide

/-- 第 2 款后半句只看危害行为。此处否定仅指本款所列事由已排除。 -/
theorem art56_criticize_negated_iff (f : Art56Facts) :
    (art56Assess f).criticizeReportAccuseRight = .negated ↔
      f.lifeHealthEndangeringAct = .negated := Iff.rfl

theorem art56_criticize_undetermined_iff (f : Art56Facts) :
    (art56Assess f).criticizeReportAccuseRight = .undetermined ↔
      f.lifeHealthEndangeringAct = .undetermined := Iff.rfl

/-- 改变第 1 款两项事实，对第 2 款两项权利的成立、否定和待核均无影响。 -/
theorem art56_rights_independent_of_rule_facts (f : Art56Facts) (process follows : FactStatus) :
    let revised := art56Assess { f with inLaborProcess := process, followsSafetyRules := follows }
    revised.refuseExecutionRight = (art56Assess f).refuseExecutionRight ∧
    revised.criticizeReportAccuseRight = (art56Assess f).criticizeReportAccuseRight :=
  ⟨rfl, rfl⟩

/-- 即使已确认违反规程，两权利在模型中仍可取任意一对状态。
固定管理人员身份成立且排除强令冒险作业，分别改变违章指挥和危害行为两项事实。 -/
theorem art56_breach_rights_combinations (command danger : FactStatus) :
    art56Assess ⟨.established, .negated, .established, command, .negated, danger⟩ =
      ⟨.negated, command, danger⟩ := by
  cases command <;> rfl

theorem art56_forced_risky_alone_gives_refuse (p q e : FactStatus) :
    (art56Assess ⟨p, q, .established, .negated, .established, e⟩).refuseExecutionRight =
      .established := by rfl

theorem art56_criticize_scope_wider_than_refuse :
    art56Assess ⟨.established, .established, .negated, .negated, .negated, .established⟩ =
      ⟨.established, .negated, .established⟩ := by decide

theorem art56_rights_not_gated_by_labor_process (p : FactStatus) :
    (art56Assess ⟨p, .established, .established, .established, .negated, .established⟩).refuseExecutionRight =
        .established ∧
      (art56Assess ⟨p, .established, .established, .established, .negated, .established⟩).criticizeReportAccuseRight =
        .established := by
  cases p <;> decide

theorem art56_two_rights_established_iff (f : Art56Facts) :
    ((art56Assess f).ruleCompliance = .established ↔
      (f.inLaborProcess = .negated ∨ f.followsSafetyRules = .established)) ∧
    ((art56Assess f).refuseExecutionRight = .established ↔
      (f.byEmployerManager = .established ∧
        (f.illegalCommand = .established ∨ f.forcedRiskyWork = .established))) ∧
    ((art56Assess f).criticizeReportAccuseRight = .established ↔
      f.lifeHealthEndangeringAct = .established) :=
  ⟨art56_rule_compliance_established_iff f, art56_refuse_established_iff f,
   art56_criticize_established_iff f⟩

/-! ## 第 57 条：国家制度建设与个案统计报告依法处理分层 -/

/-- 第 57 条事实输入：国家制度建立事实、两类对象情形是否出现及统计、报告、依法处理履行事实。 -/
@[legal_model]
structure Art57Facts where
  systemEstablished : FactStatus
  accidentOccurred : FactStatus
  diseaseOccurred : FactStatus
  statisticsDone : FactStatus
  reportedDone : FactStatus
  handledLawfully : FactStatus
  deriving Repr, DecidableEq

/-- 第 57 条组合输出。 -/
@[legal_model]
structure Art57Result where
  stateSystemEstablished : FactStatus
  caseDutyTriggered : FactStatus
  statutoryActsDone : FactStatus
  handlingCompliance : FactStatus
  deriving Repr, DecidableEq

/-- 第 2 句具体对象层面职责触发：劳动过程中发生伤亡事故或出现劳动者职业病状况任一情形即触发。 -/
@[legal_model]
def art57CaseDutyTriggered (f : Art57Facts) : FactStatus :=
  f.accidentOccurred.or f.diseaseOccurred

/-- 第 2 句法定作为齐备：统计、报告与依法处理三项均完成（纳入原文『应当依法』方式要求）。 -/
@[legal_model]
def art57StatutoryActsDone (f : Art57Facts) : FactStatus :=
  f.statisticsDone.and (f.reportedDone.and f.handledLawfully)

/-- 第 2 句职责履行合规：无触发情形时不存在未履行事项；有触发情形时须法定作为全部齐备。 -/
@[legal_model]
def art57HandlingCompliance (f : Art57Facts) : FactStatus :=
  (art57CaseDutyTriggered f).not.or (art57StatutoryActsDone f)

@[legal_model]
def art57Assess (f : Art57Facts) : Art57Result :=
  ⟨f.systemEstablished, art57CaseDutyTriggered f, art57StatutoryActsDone f,
   art57HandlingCompliance f⟩

@[legal_model] def art57Model : LegalModel (Art57Facts → Art57Result) :=
  ⟨{ source := SourceText.inEdition ⟨"cn_06_010", "2018-12-29"⟩ (.ordinary 57) "1"
       "国家建立伤亡事故和职业病统计报告和处理制度。县级以上各级人民政府劳动行政部门、有关部门和用人单位应当依法对劳动者在劳动过程中发生的伤亡事故和劳动者的职业病状况，进行统计、报告和处理。"
     methods := [.literal]
     conclusion := "国家建立伤亡事故和职业病统计报告处理制度；对劳动过程中伤亡事故和职业病状况，有关主体应依法进行统计、报告和处理。"
     scopeNote := "句1国家制度建设与句2具体对象处理职责分层；伤亡事故或职业病状况任一出现即触发对应处理职责；『依法』作为处理法定方式要求显式纳入模型。"
     externalFacts := ["国家制度是否建立、伤亡事故与职业病状况是否发生、统计报告处理是否完成及是否依法进行由外部认定。"] },
   art57Assess⟩

theorem art57_case_trigger_established_iff (f : Art57Facts) :
    (art57Assess f).caseDutyTriggered = .established ↔
      (f.accidentOccurred = .established ∨ f.diseaseOccurred = .established) := by
  rcases f with ⟨a, b, c, d, e, g⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> decide

theorem art57_case_trigger_negated_iff (f : Art57Facts) :
    (art57Assess f).caseDutyTriggered = .negated ↔
      f.accidentOccurred = .negated ∧ f.diseaseOccurred = .negated := by
  simp only [art57Assess, art57CaseDutyTriggered, FactStatus.or_eq_negated_iff]

theorem art57_case_trigger_undetermined_iff (f : Art57Facts) :
    (art57Assess f).caseDutyTriggered = .undetermined ↔
      f.accidentOccurred ≠ .established ∧ f.diseaseOccurred ≠ .established ∧
        (f.accidentOccurred = .undetermined ∨ f.diseaseOccurred = .undetermined) := by
  simp only [art57Assess, art57CaseDutyTriggered]
  cases f.accidentOccurred <;> cases f.diseaseOccurred <;> decide

theorem art57_acts_done_established_iff (f : Art57Facts) :
    (art57Assess f).statutoryActsDone = .established ↔
      (f.statisticsDone = .established ∧ f.reportedDone = .established ∧
        f.handledLawfully = .established) := by
  rcases f with ⟨a, b, c, d, e, g⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> decide

theorem art57_acts_done_negated_iff (f : Art57Facts) :
    (art57Assess f).statutoryActsDone = .negated ↔
      (f.statisticsDone = .negated ∨ f.reportedDone = .negated ∨
        f.handledLawfully = .negated) := by
  rcases f with ⟨a, b, c, d, e, g⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> decide

theorem art57_acts_done_undetermined_iff (f : Art57Facts) :
    (art57Assess f).statutoryActsDone = .undetermined ↔
      f.statisticsDone ≠ .negated ∧ f.reportedDone ≠ .negated ∧ f.handledLawfully ≠ .negated ∧
        (f.statisticsDone = .undetermined ∨ f.reportedDone = .undetermined ∨
          f.handledLawfully = .undetermined) := by
  simp only [art57Assess, art57StatutoryActsDone]
  cases f.statisticsDone <;> cases f.reportedDone <;> cases f.handledLawfully <;> decide

theorem art57_handling_compliance_established_iff (f : Art57Facts) :
    (art57Assess f).handlingCompliance = .established ↔
      ((f.accidentOccurred = .negated ∧ f.diseaseOccurred = .negated) ∨
        (f.statisticsDone = .established ∧ f.reportedDone = .established ∧
          f.handledLawfully = .established)) := by
  rcases f with ⟨a, b, c, d, e, g⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> decide

/-- 至少一类情形已确认，且统计、报告、依法处理至少一项明确欠缺。 -/
theorem art57_handling_compliance_negated_iff (f : Art57Facts) :
    (art57Assess f).handlingCompliance = .negated ↔
      (f.accidentOccurred = .established ∨ f.diseaseOccurred = .established) ∧
      (f.statisticsDone = .negated ∨ f.reportedDone = .negated ∨
        f.handledLawfully = .negated) := by
  simp only [art57Assess, art57HandlingCompliance, art57CaseDutyTriggered, art57StatutoryActsDone,
    FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 直接列出两类待核输入。尚未确认触发时，即使已知未报告也不能判定违反个案义务。 -/
theorem art57_handling_compliance_undetermined_iff (f : Art57Facts) :
    (art57Assess f).handlingCompliance = .undetermined ↔
      ((f.accidentOccurred ≠ .established ∧ f.diseaseOccurred ≠ .established ∧
          (f.accidentOccurred = .undetermined ∨ f.diseaseOccurred = .undetermined)) ∧
        ¬ (f.statisticsDone = .established ∧ f.reportedDone = .established ∧
          f.handledLawfully = .established)) ∨
      ((f.accidentOccurred = .established ∨ f.diseaseOccurred = .established) ∧
        (f.statisticsDone ≠ .negated ∧ f.reportedDone ≠ .negated ∧ f.handledLawfully ≠ .negated ∧
          (f.statisticsDone = .undetermined ∨ f.reportedDone = .undetermined ∨
            f.handledLawfully = .undetermined))) := by
  change (art57Assess f).caseDutyTriggered.not.or (art57Assess f).statutoryActsDone =
    .undetermined ↔ _
  simp only [duty_pending_iff, Ne, art57_case_trigger_undetermined_iff,
    art57_acts_done_established_iff, art57_case_trigger_established_iff,
    art57_acts_done_undetermined_iff]

/-- 只改变国家制度建立状态，个案触发、履行及合规三项均保持原值。 -/
theorem art57_system_change_preserves_case (f : Art57Facts) (state : FactStatus) :
    art57Assess { f with systemEstablished := state } =
      ⟨state, (art57Assess f).caseDutyTriggered, (art57Assess f).statutoryActsDone,
        (art57Assess f).handlingCompliance⟩ := by
  rfl

/-- 确认未报告后，法定作为必不齐备，合规取决于个案义务是否触发。
两类情形均排除、触发待核、确认触发时，合规依次为成立、待核、否定。 -/
theorem art57_missing_report_outcomes (f : Art57Facts) :
    art57Assess { f with reportedDone := .negated } =
      ⟨f.systemEstablished, f.accidentOccurred.or f.diseaseOccurred, .negated,
        (f.accidentOccurred.or f.diseaseOccurred).not⟩ := by
  simp only [art57Assess, art57HandlingCompliance, art57CaseDutyTriggered, art57StatutoryActsDone,
    FactStatus.negated_and, FactStatus.and_negated, FactStatus.or_negated]

theorem art57_disease_alone_triggers_duty :
    art57CaseDutyTriggered ⟨.established, .negated, .established, .negated, .negated, .negated⟩ =
      .established := by rfl

theorem art57_unlawful_handling_not_compliant :
    art57Assess ⟨.established, .established, .negated, .established, .established, .negated⟩ =
      ⟨.established, .established, .negated, .negated⟩ := by decide

theorem art57_system_layer_independent_of_case_layer :
    art57Assess ⟨.negated, .established, .negated, .established, .established, .established⟩ =
      ⟨.negated, .established, .established, .established⟩ := by decide

theorem art57_layers_established_iff (f : Art57Facts) :
    ((art57Assess f).stateSystemEstablished = .established ↔
      f.systemEstablished = .established) ∧
    ((art57Assess f).caseDutyTriggered = .established ↔
      (f.accidentOccurred = .established ∨ f.diseaseOccurred = .established)) ∧
    ((art57Assess f).statutoryActsDone = .established ↔
      (f.statisticsDone = .established ∧ f.reportedDone = .established ∧
        f.handledLawfully = .established)) ∧
    ((art57Assess f).handlingCompliance = .established ↔
      ((f.accidentOccurred = .negated ∧ f.diseaseOccurred = .negated) ∨
        (f.statisticsDone = .established ∧ f.reportedDone = .established ∧
          f.handledLawfully = .established))) :=
  ⟨Iff.rfl, art57_case_trigger_established_iff f,
   art57_acts_done_established_iff f, art57_handling_compliance_established_iff f⟩

/-! ## 条号钉定核对 -/

theorem art52Model_article_pinned : art52Model.reading.source.provision.article = .ordinary 52 := by decide

theorem art53Model_article_pinned : art53Model.reading.source.provision.article = .ordinary 53 := by decide

theorem art54Model_article_pinned : art54Model.reading.source.provision.article = .ordinary 54 := by decide

theorem art55Model_article_pinned : art55Model.reading.source.provision.article = .ordinary 55 := by decide

theorem art56Model_article_pinned : art56Model.reading.source.provision.article = .ordinary 56 := by decide

theorem art57Model_article_pinned : art57Model.reading.source.provision.article = .ordinary 57 := by decide

/-! ## 上游抽取记录类型化映射与对照投影（第 52–57 条共 9 条） -/

@[legal_model, legal_non_action]
inductive ClauseArt52Duty where
  | systemBuild | standardsExecute | safetyEducate
  deriving DecidableEq, Repr

@[legal_model] def art52DutyClauses : LegalModel (List ClauseArt52Duty) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_06_010", "2018-12-29"⟩ (.ordinary 52) "1"
      "用人单位必须建立、健全劳动安全卫生制度，严格执行国家劳动安全卫生规程和标准，对劳动者进行劳动安全卫生教育，防止劳动过程中的事故，减少职业危害。")
    "用人单位须建立制度、执行规程标准、开展安全教育并预防事故减少职业危害。" "第52条义务抽取记录整体映射。"
    [.systemBuild, .standardsExecute, .safetyEducate]

@[legal_model] def art52DutyMapping : EnumerationMapping art52DutyClauses :=
  art52DutyClauses.mapSingleExplicit
    "用人单位必须建立、健全劳动安全卫生制度，严格执行国家劳动安全卫生规程和标准，对劳动者进行劳动安全卫生教育，防止劳动过程中的事故，减少职业危害。"
    [.systemBuild, .standardsExecute, .safetyEducate]

@[norm_projection] def art52DutyProjection : EnumerationProjection art52DutyClauses :=
  { relation := .duty
    actor := "用人单位"
    prerequisites := []
    decode := fun text =>
      art52DutyMapping.decodeExact "建立、健全劳动安全卫生制度，严格执行国家劳动安全卫生规程和标准，对劳动者进行劳动安全卫生教育，防止劳动过程中的事故，减少职业危害" "用人单位必须建立、健全劳动安全卫生制度，严格执行国家劳动安全卫生规程和标准，对劳动者进行劳动安全卫生教育，防止劳动过程中的事故，减少职业危害。" text
    variants := [(fun t => t.replace "防止" "放任", none)]
    wrongActors := ["劳动者"]
    auditModelOmissions := true }

@[legal_model, legal_non_action]
inductive ClauseArt53Standard where
  | facilityDutyScope | facilityNationalStandard
  deriving DecidableEq, Repr

@[legal_model] def art53StandardClauses : LegalModel (List ClauseArt53Standard) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_06_010", "2018-12-29"⟩ (.ordinary 53) "1"
      "劳动安全卫生设施必须符合国家规定的标准。")
    "劳动安全卫生设施须符合国家规定标准。" "第53条第1款抽取记录（主体为外部提取的用人单位）。"
    [.facilityDutyScope, .facilityNationalStandard]

@[legal_model] def art53StandardMapping : EnumerationMapping art53StandardClauses :=
  art53StandardClauses.mapSingleExplicit
    "劳动安全卫生设施必须符合国家规定的标准。"
    [.facilityDutyScope, .facilityNationalStandard]

@[norm_projection] def art53StandardProjection : EnumerationProjection art53StandardClauses :=
  { relation := .duty
    actor := "用人单位"
    prerequisites := []
    decode := fun text =>
      art53StandardMapping.decodeExact "劳动安全卫生设施符合国家规定的标准" "劳动安全卫生设施必须符合国家规定的标准。" text
    variants := [(fun t => t.replace "符合" "偏离", none)]
    wrongActors := ["劳动者"]
    auditModelOmissions := true }

@[legal_model, legal_non_action]
inductive ClauseArt53ThreeSimult where
  | newExpansionScope | simultDesignBuildUse
  deriving DecidableEq, Repr

@[legal_model] def art53ThreeSimultClauses : LegalModel (List ClauseArt53ThreeSimult) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_06_010", "2018-12-29"⟩ (.ordinary 53) "2"
      "新建、改建、扩建工程的劳动安全卫生设施必须与主体工程同时设计、同时施工、同时投入生产和使用。")
    "新建改扩建工程劳动安全卫生设施须与主体工程三同时。" "第53条第2款抽取记录（前提含新建、改建、扩建工程）。"
    [.newExpansionScope, .simultDesignBuildUse]

@[legal_model] def art53ThreeSimultMapping : EnumerationMapping art53ThreeSimultClauses :=
  art53ThreeSimultClauses.mapSingleExplicit
    "新建、改建、扩建工程的劳动安全卫生设施必须与主体工程同时设计、同时施工、同时投入生产和使用。"
    [.newExpansionScope, .simultDesignBuildUse]

@[norm_projection] def art53ThreeSimultProjection : EnumerationProjection art53ThreeSimultClauses :=
  { relation := .duty
    actor := "建设单位"
    prerequisites := ["新建、改建、扩建工程"]
    decode := fun text =>
      art53ThreeSimultMapping.decodeExact "劳动安全卫生设施与主体工程同时设计、同时施工、同时投入生产和使用" "新建、改建、扩建工程的劳动安全卫生设施必须与主体工程同时设计、同时施工、同时投入生产和使用。" text
    variants := [(fun t => t.replace "同时" "先后", none)]
    wrongActors := ["劳动者"]
    auditModelOmissions := true }

@[legal_model, legal_non_action]
inductive ClauseArt54ProtectionCheck where
  | safetyConditionGear | periodicHealthCheck
  deriving DecidableEq, Repr

@[legal_model] def art54ProtectionCheckClauses : LegalModel (List ClauseArt54ProtectionCheck) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_06_010", "2018-12-29"⟩ (.ordinary 54) "1"
      "用人单位必须为劳动者提供符合国家规定的劳动安全卫生条件和必要的劳动防护用品，对从事有职业危害作业的劳动者应当定期进行健康检查。")
    "用人单位须提供安全条件与防护用品并对职业危害岗位劳动者定期体检。" "第54条抽取记录（『定期』为程序时间限定）。"
    [.safetyConditionGear, .periodicHealthCheck]

@[legal_model] def art54ProtectionCheckMapping : EnumerationMapping art54ProtectionCheckClauses :=
  art54ProtectionCheckClauses.mapSingleExplicit
    "用人单位必须为劳动者提供符合国家规定的劳动安全卫生条件和必要的劳动防护用品，对从事有职业危害作业的劳动者应当定期进行健康检查。"
    [.safetyConditionGear, .periodicHealthCheck]

@[norm_projection] def art54ProtectionCheckProjection : EnumerationProjection art54ProtectionCheckClauses :=
  { relation := .duty
    actor := "用人单位"
    prerequisites := []
    proceduralTiming := some "定期"
    decode := fun text =>
      art54ProtectionCheckMapping.decodeExact "提供符合国家规定的劳动安全卫生条件和必要的劳动防护用品，对从事有职业危害作业的劳动者定期进行健康检查" "用人单位必须为劳动者提供符合国家规定的劳动安全卫生条件和必要的劳动防护用品，对从事有职业危害作业的劳动者应当定期进行健康检查。" text
    variants := [(fun t => t.replace "定期" "一次", none)]
    wrongActors := ["劳动者"]
    auditModelOmissions := true }

@[legal_model, legal_non_action]
inductive ClauseArt55TrainingQual where
  | specialOperationScope | trainingAndQualification
  deriving DecidableEq, Repr

@[legal_model] def art55TrainingQualClauses : LegalModel (List ClauseArt55TrainingQual) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_06_010", "2018-12-29"⟩ (.ordinary 55) "1"
      "从事特种作业的劳动者必须经过专门培训并取得特种作业资格。")
    "从事特种作业劳动者须经专门培训并取得特种作业资格。" "第55条抽取记录（培训与资格并列必备）。"
    [.specialOperationScope, .trainingAndQualification]

@[legal_model] def art55TrainingQualMapping : EnumerationMapping art55TrainingQualClauses :=
  art55TrainingQualClauses.mapSingleExplicit
    "从事特种作业的劳动者必须经过专门培训并取得特种作业资格。"
    [.specialOperationScope, .trainingAndQualification]

@[norm_projection] def art55TrainingQualProjection : EnumerationProjection art55TrainingQualClauses :=
  { relation := .duty
    actor := "从事特种作业的劳动者"
    prerequisites := ["从事特种作业"]
    decode := fun text =>
      art55TrainingQualMapping.decodeExact "经过专门培训并取得特种作业资格" "从事特种作业的劳动者必须经过专门培训并取得特种作业资格。" text
    variants := [(fun t => t.replace "取得" "免除", none)]
    wrongActors := ["用人单位"]
    auditModelOmissions := true }

@[legal_model, legal_non_action]
inductive ClauseArt56ObserveRules where
  | laborProcessScope | strictlyObserveRules
  deriving DecidableEq, Repr

@[legal_model] def art56ObserveRulesClauses : LegalModel (List ClauseArt56ObserveRules) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_06_010", "2018-12-29"⟩ (.ordinary 56) "1"
      "劳动者在劳动过程中必须严格遵守安全操作规程。")
    "劳动者在劳动过程中必须严格遵守安全操作规程。" "第56条第1款抽取记录。"
    [.laborProcessScope, .strictlyObserveRules]

@[legal_model] def art56ObserveRulesMapping : EnumerationMapping art56ObserveRulesClauses :=
  art56ObserveRulesClauses.mapSingleExplicit
    "劳动者在劳动过程中必须严格遵守安全操作规程。"
    [.laborProcessScope, .strictlyObserveRules]

@[norm_projection] def art56ObserveRulesProjection : EnumerationProjection art56ObserveRulesClauses :=
  { relation := .duty
    actor := "劳动者"
    prerequisites := ["在劳动过程中"]
    decode := fun text =>
      art56ObserveRulesMapping.decodeExact "严格遵守安全操作规程" "劳动者在劳动过程中必须严格遵守安全操作规程。" text
    variants := [(fun t => t.replace "遵守" "违反", none)]
    wrongActors := ["用人单位"]
    auditModelOmissions := true }

@[legal_model, legal_non_action]
inductive ClauseArt56RefuseCriticize where
  | refuseIllegalCommand | criticizeEndangeringAct
  deriving DecidableEq, Repr

@[legal_model] def art56RefuseCriticizeClauses : LegalModel (List ClauseArt56RefuseCriticize) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_06_010", "2018-12-29"⟩ (.ordinary 56) "2"
      "劳动者对用人单位管理人员违章指挥、强令冒险作业，有权拒绝执行；对危害生命安全和身体健康的行为，有权提出批评、检举和控告。")
    "劳动者对违章指挥强令冒险作业有权拒绝执行，对危害行为有权批评检举控告。" "第56条第2款抽取记录（上游将两组权利事项合并为一个what字段）。"
    [.refuseIllegalCommand, .criticizeEndangeringAct]

@[legal_model] def art56RefuseCriticizeMapping : EnumerationMapping art56RefuseCriticizeClauses :=
  art56RefuseCriticizeClauses.mapSingleExplicit
    "劳动者对用人单位管理人员违章指挥、强令冒险作业，有权拒绝执行；对危害生命安全和身体健康的行为，有权提出批评、检举和控告。"
    [.refuseIllegalCommand, .criticizeEndangeringAct]

@[norm_projection] def art56RefuseCriticizeProjection : EnumerationProjection art56RefuseCriticizeClauses :=
  { relation := .right
    actor := "劳动者"
    prerequisites := ["用人单位管理人员违章指挥、强令冒险作业；危害生命安全和身体健康的行为"]
    decode := fun text =>
      art56RefuseCriticizeMapping.decodeExact "对用人单位管理人员违章指挥、强令冒险作业拒绝执行；对危害生命安全和身体健康的行为提出批评、检举和控告" "劳动者对用人单位管理人员违章指挥、强令冒险作业，有权拒绝执行；对危害生命安全和身体健康的行为，有权提出批评、检举和控告。" text
    variants := [(fun t => t.replace "拒绝" "服从", none)]
    wrongActors := ["用人单位"]
    auditModelOmissions := true }

@[legal_model, legal_non_action]
inductive ClauseArt57StateSystem where
  | stateInstitutionBuild
  deriving DecidableEq, Repr

@[legal_model] def art57StateSystemClauses : LegalModel (List ClauseArt57StateSystem) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_06_010", "2018-12-29"⟩ (.ordinary 57) "1"
      "国家建立伤亡事故和职业病统计报告和处理制度。")
    "国家建立伤亡事故和职业病统计报告和处理制度。" "第57条第1句抽取记录（关系类型为程序/制度建设）。"
    [.stateInstitutionBuild]

@[legal_model] def art57StateSystemMapping : EnumerationMapping art57StateSystemClauses :=
  art57StateSystemClauses.mapSingleExplicit
    "国家建立伤亡事故和职业病统计报告和处理制度。"
    [.stateInstitutionBuild]

@[norm_projection] def art57StateSystemProjection : EnumerationProjection art57StateSystemClauses :=
  { relation := .procedure
    actor := "国家"
    prerequisites := []
    decode := fun text =>
      art57StateSystemMapping.decodeExact "建立伤亡事故和职业病统计报告和处理制度" "国家建立伤亡事故和职业病统计报告和处理制度。" text
    variants := [(fun t => t.replace "建立" "撤销", none)]
    wrongActors := ["劳动者"]
    auditModelOmissions := true }

@[legal_model, legal_non_action]
inductive ClauseArt57CaseHandling where
  | accidentDiseaseScope | statReportHandleDuty
  deriving DecidableEq, Repr

@[legal_model] def art57CaseHandlingClauses : LegalModel (List ClauseArt57CaseHandling) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_06_010", "2018-12-29"⟩ (.ordinary 57) "1"
      "县级以上各级人民政府劳动行政部门、有关部门和用人单位应当依法对劳动者在劳动过程中发生的伤亡事故和劳动者的职业病状况，进行统计、报告和处理。")
    "有关主体依法对伤亡事故和职业病状况进行统计、报告和处理。" "第57条第2句抽取记录（主体含劳动行政部门、有关部门和用人单位）。"
    [.accidentDiseaseScope, .statReportHandleDuty]

@[legal_model] def art57CaseHandlingMapping : EnumerationMapping art57CaseHandlingClauses :=
  art57CaseHandlingClauses.mapSingleExplicit
    "县级以上各级人民政府劳动行政部门、有关部门和用人单位应当依法对劳动者在劳动过程中发生的伤亡事故和劳动者的职业病状况，进行统计、报告和处理。"
    [.accidentDiseaseScope, .statReportHandleDuty]

@[norm_projection] def art57CaseHandlingProjection : EnumerationProjection art57CaseHandlingClauses :=
  { relation := .duty
    actor := "县级以上各级人民政府劳动行政部门、有关部门和用人单位"
    prerequisites := ["劳动者在劳动过程中发生伤亡事故或职业病"]
    decode := fun text =>
      art57CaseHandlingMapping.decodeExact "对劳动者在劳动过程中发生的伤亡事故和劳动者的职业病状况进行统计、报告和处理" "县级以上各级人民政府劳动行政部门、有关部门和用人单位应当依法对劳动者在劳动过程中发生的伤亡事故和劳动者的职业病状况，进行统计、报告和处理。" text
    variants := [(fun t => t.replace "处理" "搁置", none)]
    wrongActors := ["劳动者"]
    auditModelOmissions := true }

/-! ## 第六章九条抽取记录的出处与解码结果

抽取文本不总是逐字等同于法条。逐条核对固定原文、抽取的主体和条件，以及规范语句能解出的词项。
第 57 条的两句共用同一条款位置，分别核对原句后再与业务模型的完整引文对照。
-/

@[legal_auxiliary "对任意枚举映射证明精确文本比对的通用性质，各条的主体、条件和引文另在对应定理核对。"] private theorem chapter_decode_exact {α : Type} {model : LegalModel (List α)}
    (mapping : EnumerationMapping model) (original statement text : String)
    (hs : statement.isEmpty = false) (ho : original.isEmpty = false)
    (hm : mapping.decode original = some model.expected) :
    mapping.decodeExact statement original text =
      if text = statement then some model.expected else none := by
  by_cases h : text = statement
  · subst text
    simp [EnumerationMapping.decodeExact, guard, hs, ho, hm]
  · simp [EnumerationMapping.decodeExact, guard, h]

theorem art52_duty_record_exact (text : String) :
    art52DutyClauses.reading.source =
      SourceText.inEdition ⟨"cn_06_010", "2018-12-29"⟩ (.ordinary 52) "1"
        "用人单位必须建立、健全劳动安全卫生制度，严格执行国家劳动安全卫生规程和标准，对劳动者进行劳动安全卫生教育，防止劳动过程中的事故，减少职业危害。" ∧
    art52DutyProjection.relation = .duty ∧
    art52DutyProjection.actor = "用人单位" ∧
    art52DutyProjection.prerequisites = [] ∧
    art52DutyProjection.proceduralTiming = none ∧
    art52DutyClauses.expected = [.systemBuild, .standardsExecute, .safetyEducate] ∧
    art52DutyProjection.decode text =
      if text = "建立、健全劳动安全卫生制度，严格执行国家劳动安全卫生规程和标准，对劳动者进行劳动安全卫生教育，防止劳动过程中的事故，减少职业危害"
      then some art52DutyClauses.expected else none := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  apply chapter_decode_exact art52DutyMapping art52DutyClauses.reading.source.quotation <;>
    decide +kernel

theorem art53_standard_record_exact (text : String) :
    art53StandardClauses.reading.source =
      SourceText.inEdition ⟨"cn_06_010", "2018-12-29"⟩ (.ordinary 53) "1"
        "劳动安全卫生设施必须符合国家规定的标准。" ∧
    art53StandardProjection.relation = .duty ∧
    art53StandardProjection.actor = "用人单位" ∧
    art53StandardProjection.prerequisites = [] ∧
    art53StandardProjection.proceduralTiming = none ∧
    art53StandardClauses.expected = [.facilityDutyScope, .facilityNationalStandard] ∧
    art53StandardProjection.decode text =
      if text = "劳动安全卫生设施符合国家规定的标准"
      then some art53StandardClauses.expected else none := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  apply chapter_decode_exact art53StandardMapping art53StandardClauses.reading.source.quotation <;>
    decide +kernel

theorem art53_three_simult_record_exact (text : String) :
    art53ThreeSimultClauses.reading.source =
      SourceText.inEdition ⟨"cn_06_010", "2018-12-29"⟩ (.ordinary 53) "2"
        "新建、改建、扩建工程的劳动安全卫生设施必须与主体工程同时设计、同时施工、同时投入生产和使用。" ∧
    art53ThreeSimultProjection.relation = .duty ∧
    art53ThreeSimultProjection.actor = "建设单位" ∧
    art53ThreeSimultProjection.prerequisites = ["新建、改建、扩建工程"] ∧
    art53ThreeSimultProjection.proceduralTiming = none ∧
    art53ThreeSimultClauses.expected = [.newExpansionScope, .simultDesignBuildUse] ∧
    art53ThreeSimultProjection.decode text =
      if text = "劳动安全卫生设施与主体工程同时设计、同时施工、同时投入生产和使用"
      then some art53ThreeSimultClauses.expected else none := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  apply chapter_decode_exact art53ThreeSimultMapping art53ThreeSimultClauses.reading.source.quotation <;>
    decide +kernel

theorem art54_protection_check_record_exact (text : String) :
    art54ProtectionCheckClauses.reading.source =
      SourceText.inEdition ⟨"cn_06_010", "2018-12-29"⟩ (.ordinary 54) "1"
        "用人单位必须为劳动者提供符合国家规定的劳动安全卫生条件和必要的劳动防护用品，对从事有职业危害作业的劳动者应当定期进行健康检查。" ∧
    art54ProtectionCheckProjection.relation = .duty ∧
    art54ProtectionCheckProjection.actor = "用人单位" ∧
    art54ProtectionCheckProjection.prerequisites = [] ∧
    art54ProtectionCheckProjection.proceduralTiming = some "定期" ∧
    art54ProtectionCheckClauses.expected = [.safetyConditionGear, .periodicHealthCheck] ∧
    art54ProtectionCheckProjection.decode text =
      if text = "提供符合国家规定的劳动安全卫生条件和必要的劳动防护用品，对从事有职业危害作业的劳动者定期进行健康检查"
      then some art54ProtectionCheckClauses.expected else none := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  apply chapter_decode_exact art54ProtectionCheckMapping art54ProtectionCheckClauses.reading.source.quotation <;>
    decide +kernel

theorem art55_training_qual_record_exact (text : String) :
    art55TrainingQualClauses.reading.source =
      SourceText.inEdition ⟨"cn_06_010", "2018-12-29"⟩ (.ordinary 55) "1"
        "从事特种作业的劳动者必须经过专门培训并取得特种作业资格。" ∧
    art55TrainingQualProjection.relation = .duty ∧
    art55TrainingQualProjection.actor = "从事特种作业的劳动者" ∧
    art55TrainingQualProjection.prerequisites = ["从事特种作业"] ∧
    art55TrainingQualProjection.proceduralTiming = none ∧
    art55TrainingQualClauses.expected = [.specialOperationScope, .trainingAndQualification] ∧
    art55TrainingQualProjection.decode text =
      if text = "经过专门培训并取得特种作业资格"
      then some art55TrainingQualClauses.expected else none := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  apply chapter_decode_exact art55TrainingQualMapping art55TrainingQualClauses.reading.source.quotation <;>
    decide +kernel

theorem art56_observe_record_exact (text : String) :
    art56ObserveRulesClauses.reading.source =
      SourceText.inEdition ⟨"cn_06_010", "2018-12-29"⟩ (.ordinary 56) "1"
        "劳动者在劳动过程中必须严格遵守安全操作规程。" ∧
    art56ObserveRulesProjection.relation = .duty ∧
    art56ObserveRulesProjection.actor = "劳动者" ∧
    art56ObserveRulesProjection.prerequisites = ["在劳动过程中"] ∧
    art56ObserveRulesProjection.proceduralTiming = none ∧
    art56ObserveRulesClauses.expected = [.laborProcessScope, .strictlyObserveRules] ∧
    art56ObserveRulesProjection.decode text =
      if text = "严格遵守安全操作规程"
      then some art56ObserveRulesClauses.expected else none := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  apply chapter_decode_exact art56ObserveRulesMapping art56ObserveRulesClauses.reading.source.quotation <;>
    decide +kernel

theorem art56_rights_record_exact (text : String) :
    art56RefuseCriticizeClauses.reading.source =
      SourceText.inEdition ⟨"cn_06_010", "2018-12-29"⟩ (.ordinary 56) "2"
        "劳动者对用人单位管理人员违章指挥、强令冒险作业，有权拒绝执行；对危害生命安全和身体健康的行为，有权提出批评、检举和控告。" ∧
    art56RefuseCriticizeProjection.relation = .right ∧
    art56RefuseCriticizeProjection.actor = "劳动者" ∧
    art56RefuseCriticizeProjection.prerequisites = ["用人单位管理人员违章指挥、强令冒险作业；危害生命安全和身体健康的行为"] ∧
    art56RefuseCriticizeProjection.proceduralTiming = none ∧
    art56RefuseCriticizeClauses.expected = [.refuseIllegalCommand, .criticizeEndangeringAct] ∧
    art56RefuseCriticizeProjection.decode text =
      if text = "对用人单位管理人员违章指挥、强令冒险作业拒绝执行；对危害生命安全和身体健康的行为提出批评、检举和控告"
      then some art56RefuseCriticizeClauses.expected else none := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  apply chapter_decode_exact art56RefuseCriticizeMapping art56RefuseCriticizeClauses.reading.source.quotation <;>
    decide +kernel

theorem art57_system_record_exact (text : String) :
    art57StateSystemClauses.reading.source =
      SourceText.inEdition ⟨"cn_06_010", "2018-12-29"⟩ (.ordinary 57) "1"
        "国家建立伤亡事故和职业病统计报告和处理制度。" ∧
    art57StateSystemProjection.relation = .procedure ∧
    art57StateSystemProjection.actor = "国家" ∧
    art57StateSystemProjection.prerequisites = [] ∧
    art57StateSystemProjection.proceduralTiming = none ∧
    art57StateSystemClauses.expected = [.stateInstitutionBuild] ∧
    art57StateSystemProjection.decode text =
      if text = "建立伤亡事故和职业病统计报告和处理制度"
      then some art57StateSystemClauses.expected else none := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  apply chapter_decode_exact art57StateSystemMapping art57StateSystemClauses.reading.source.quotation <;>
    decide +kernel

theorem art57_case_record_exact (text : String) :
    art57CaseHandlingClauses.reading.source =
      SourceText.inEdition ⟨"cn_06_010", "2018-12-29"⟩ (.ordinary 57) "1"
        "县级以上各级人民政府劳动行政部门、有关部门和用人单位应当依法对劳动者在劳动过程中发生的伤亡事故和劳动者的职业病状况，进行统计、报告和处理。" ∧
    art57CaseHandlingProjection.relation = .duty ∧
    art57CaseHandlingProjection.actor = "县级以上各级人民政府劳动行政部门、有关部门和用人单位" ∧
    art57CaseHandlingProjection.prerequisites = ["劳动者在劳动过程中发生伤亡事故或职业病"] ∧
    art57CaseHandlingProjection.proceduralTiming = none ∧
    art57CaseHandlingClauses.expected = [.accidentDiseaseScope, .statReportHandleDuty] ∧
    art57CaseHandlingProjection.decode text =
      if text = "对劳动者在劳动过程中发生的伤亡事故和劳动者的职业病状况进行统计、报告和处理"
      then some art57CaseHandlingClauses.expected else none := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  apply chapter_decode_exact art57CaseHandlingMapping art57CaseHandlingClauses.reading.source.quotation <;>
    decide +kernel

/-- 第 53、56 条的第 1 款分别作为支持法源，第 2 款作为主法源。
第 57 条按原顺序合并两句，不将第二句误作第 2 款。 -/
theorem chapter_model_sources_exact :
    art52Model.reading.source = art52DutyClauses.reading.source ∧
    art53Model.reading.supporting.map (·.source) = [art53StandardClauses.reading.source] ∧
    art53Model.reading.source = art53ThreeSimultClauses.reading.source ∧
    art54Model.reading.source = art54ProtectionCheckClauses.reading.source ∧
    art55Model.reading.source = art55TrainingQualClauses.reading.source ∧
    art56Model.reading.supporting.map (·.source) = [art56ObserveRulesClauses.reading.source] ∧
    art56Model.reading.source = art56RefuseCriticizeClauses.reading.source ∧
    art57Model.reading.source.provision = art57StateSystemClauses.reading.source.provision ∧
    art57Model.reading.source.provision = art57CaseHandlingClauses.reading.source.provision ∧
    art57Model.reading.source.quotation =
      art57StateSystemClauses.reading.source.quotation ++
        art57CaseHandlingClauses.reading.source.quotation := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  decide +kernel

/-- 各条的法律模型沿用相应组合判断入口。 -/
theorem chapter_model_functions_exact :
    art52Model.expected = art52Assess ∧ art53Model.expected = art53Assess ∧
    art54Model.expected = art54Assess ∧ art55Model.expected = art55Assess ∧
    art56Model.expected = art56Assess ∧ art57Model.expected = art57Assess :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

section CrossLawBridge

open CnLaw.Semantics.WorkerSafeguards.WorkplaceRights

/-! ## 跨法衔接：《劳动法》第 56 条拒绝权与《安全生产法》第 54 条拒绝权模型对照

两套既有模型分别建模《劳动法》（`cn_06_010`，2018-12-29）第 56 条第 2 款与《安全生产法》（`cn_06_016`，
2021-09-01）第 54 条第 1 款的拒绝违章指挥、强令冒险作业权，均采「两类事由任一成立即可拒绝」的事由析取口径，
但《劳动法》本款明写「对用人单位管理人员」的指令，而 `mayRefuse` 只以从业人员身份是否
`.established` 为门控、其余身份输入一律保守返回 `.undetermined`。本节把两侧主体前提按同一三值输入 `w` 作对照
映射（不宣称两法在法学上完全同义），用全称定理精确给出两者全域相等的充要条件与分歧输入形态；不修改两侧既有定义。
-/

/-- 跨模型拒绝权对照输入构造：把主体前提对齐输入 `w` 放在劳动法侧 `byEmployerManager` 槽位，
三类事由槽位放 `illegalCommand`、`forcedRiskyWork`；与拒绝权分量无关的另外三个字段固定为成立。 -/
@[legal_auxiliary "构造跨法拒绝权比较输入，非拒绝权分量固定无关常量以聚焦第56条与安法第54条拒绝权函数"]
def bridgeRefuseFacts (w illegal forced : FactStatus) : Art56Facts :=
  { inLaborProcess := .established
    followsSafetyRules := .established
    byEmployerManager := w
    illegalCommand := illegal
    forcedRiskyWork := forced
    lifeHealthEndangeringAct := .established }

/-- 组合模型拒绝权分量与单独拒绝权函数的一致投影（对任意输入成立）。 -/
theorem art56_assess_refuse_projection (f : Art56Facts) :
    (art56Assess f).refuseExecutionRight = art56RefuseExecutionRight f := by
  rfl

/-- 《安全生产法》侧 `mayRefuse` 在三值输入上的精确化简：仅当主体输入确认成立时取两事由析取，否则保守给待核。 -/
theorem bridge_may_refuse_reduce (w illegal forced : FactStatus) :
    mayRefuse.expected w illegal forced =
      (if w = .established then illegal.or forced else .undetermined) := by
  cases w <;> cases illegal <;> cases forced <;> decide

/-- 跨法全域相等充要：两侧主体前提对齐为同一 `w` 时，两模型拒绝权输出相等当且仅当
`w` 确认成立（两侧均按事由析取），或 `w` 待核且两类事由至少一项未被否定（两侧同得待核）。
27 种三值输入组合中恰有 17 种满足该条件。 -/
theorem bridge_refuse_eq_all_inputs_iff (w illegal forced : FactStatus) :
    art56RefuseExecutionRight (bridgeRefuseFacts w illegal forced) =
        mayRefuse.expected w illegal forced ↔
      (w = .established ∨
        (w = .undetermined ∧ (illegal ≠ .negated ∨ forced ≠ .negated))) := by
  cases w <;> cases illegal <;> cases forced <;> decide

/-- 主体前提确认成立时，两模型在全部 9 种事由组合下拒绝权输出完全相等（均等于事由强克莱尼析取）。 -/
theorem bridge_refuse_equal_when_manager_established (illegal forced : FactStatus) :
    art56RefuseExecutionRight (bridgeRefuseFacts .established illegal forced) =
      mayRefuse.expected .established illegal forced := by
  cases illegal <;> cases forced <;> decide

/-- 主体前提确认成立且事由析取成立时两模型同得拒绝权成立；其否定端亦给充要（事由析取否定即两事由均否定）。 -/
theorem bridge_aligned_established_iff (illegal forced : FactStatus) :
    (art56RefuseExecutionRight (bridgeRefuseFacts .established illegal forced) = .established ∧
      mayRefuse.expected .established illegal forced = .established) ↔
      (illegal = .established ∨ forced = .established) := by
  cases illegal <;> cases forced <;> decide

theorem bridge_aligned_negated_iff (illegal forced : FactStatus) :
    (art56RefuseExecutionRight (bridgeRefuseFacts .established illegal forced) = .negated ↔
      (illegal = .negated ∧ forced = .negated)) ∧
    (mayRefuse.expected .established illegal forced = .negated ↔
      (illegal = .negated ∧ forced = .negated)) := by
  cases illegal <;> cases forced <;> decide

/-- 主体前提否定时的精确分歧形态：劳动法侧因 `byEmployerManager` 强克莱尼合取否定而输出否定，
安法侧因主体非 `.established` 保守返回待核；全部 9 种事由组合均如此。 -/
theorem bridge_diverge_when_subject_negated (illegal forced : FactStatus) :
    art56RefuseExecutionRight (bridgeRefuseFacts .negated illegal forced) = .negated ∧
      mayRefuse.expected .negated illegal forced = .undetermined := by
  cases illegal <;> cases forced <;> decide

/-- 主体前提待核且两类事由均明确否定时的分歧见证：劳动法侧强克莱尼合取判否定，安法侧仍保留待核。 -/
theorem bridge_pending_subject_negated_grounds_diverge :
    art56RefuseExecutionRight (bridgeRefuseFacts .undetermined .negated .negated) = .negated ∧
      mayRefuse.expected .undetermined .negated .negated = .undetermined := by
  decide

/-- 拒绝权一致性不受 `Art56Facts` 其余非拒绝字段影响：对任意两个只在前三槽不同而拒绝三槽相同的输入，
本桥接结论同样适用于 `art56Assess` 输出的拒绝权分量。 -/
theorem bridge_art56_assess_refuse_eq_may_refuse_iff (w illegal forced : FactStatus) :
    (art56Assess (bridgeRefuseFacts w illegal forced)).refuseExecutionRight =
        mayRefuse.expected w illegal forced ↔
      (w = .established ∨
        (w = .undetermined ∧ (illegal ≠ .negated ∨ forced ≠ .negated))) :=
  bridge_refuse_eq_all_inputs_iff w illegal forced

end CrossLawBridge

section CrossLawGearBridge

open CnLaw.Semantics.WorkplaceSafety.SiteProtection (personalProtection)

/-! ## 跨法衔接：《劳动法》第 54 条一般防护与《安全生产法》第 45 条现场防护用品模型对照

《劳动法》（`cn_06_010`，版别键 `2018-12-29`）第 54 条区分面向全体劳动者的一般防护义务
（安全卫生条件与必要防护用品）与面向职业危害岗位劳动者的定期体检义务；《安全生产法》
（`cn_06_016`，版别键 `2021-09-01`）第 45 条第 1 款就劳动防护用品同时规定提供达标用品与
监督、教育从业人员按使用规则佩戴使用。本节仅新增辅助输入构造与纯定理，在明示的对齐槽位上映射
两侧既有模型作三值对照：不修改两侧既有定义、法律模型或类型化投影，不新增覆盖分片登记，
也不把模型对照结论外推为两法标准外延、监督教育完成度或体检周期的同一性断言。
-/

/-- 第 54 条一般防护对照输入：`c` 进 `conditionsProvided`、`p` 进 `protectiveGearProvided`；
该分量不读取后两个体检字段，固定为 `.undetermined` 以明示其不参与本组一般防护比较。 -/
@[legal_auxiliary "构造跨法一般防护比较的劳动法第54条输入，不参与该分量的体检两槽固定为待核"]
def bridgeArt54GearFacts (c p : FactStatus) : Art54Facts :=
  { conditionsProvided := c
    protectiveGearProvided := p
    occupationalHazardExposure := .undetermined
    periodicHealthCheckDone := .undetermined }

/-- 第 54 条体检维度对照输入：条件与用品槽固定为 `.established` 以隔离第 54 条定期体检义务的纯函数行为。 -/
@[legal_auxiliary "构造跨法体检维度比较的劳动法第54条输入，条件与用品槽固定成立以隔离体检分量"]
def bridgeArt54HealthFacts (haz hc : FactStatus) : Art54Facts :=
  { conditionsProvided := .established
    protectiveGearProvided := .established
    occupationalHazardExposure := haz
    periodicHealthCheckDone := hc }

/-- 安法第 45 条模型函数体展开：适用前提 `u` 确认为 `.established` 时取用品、监督、教育三项强克莱尼合取，
否则返回 `.undetermined`（对全部 `3^4 = 81` 组输入成立）。 -/
theorem bridge_ws_art45_reduce (u p s e : FactStatus) :
    personalProtection.expected u p s e =
      (if u = .established then (p.and s).and e else .undetermined) := by
  cases u <;> cases p <;> cases s <;> cases e <;> decide

/-- 劳动法第 54 条一般防护对照输入代入后化简为条件槽与用品槽的强克莱尼合取（不读取固定的体检字段）。 -/
theorem bridge_art54_general_reduce (c p : FactStatus) :
    art54GeneralProtectionCompliance (bridgeArt54GearFacts c p) = c.and p := by
  cases c <;> cases p <;> decide

/-- 安法第 45 条模型输出成立的全称充要：须同时满足适用前提确认、达标用品提供、监督佩戴、教育佩戴四项成立。 -/
theorem bridge_ws_art45_established_iff (u p s e : FactStatus) :
    personalProtection.expected u p s e = .established ↔
      (u = .established ∧ p = .established ∧ s = .established ∧ e = .established) := by
  cases u <;> cases p <;> cases s <;> cases e <;> decide

/-- 安法第 45 条模型输出否定的全称充要：适用前提确认成立，且用品提供、监督、教育三项至少一项明确否定。 -/
theorem bridge_ws_art45_negated_iff (u p s e : FactStatus) :
    personalProtection.expected u p s e = .negated ↔
      (u = .established ∧ (p = .negated ∨ s = .negated ∨ e = .negated)) := by
  cases u <;> cases p <;> cases s <;> cases e <;> decide

/-- 劳动法第 54 条一般防护分量成立与否定的双充要：成立须条件与用品均成立，否定则条件或用品任一明确否定
（强克莱尼合取使明确否定不被另一槽待核覆盖）。 -/
theorem bridge_art54_general_established_and_negated_iff (c p : FactStatus) :
    (art54GeneralProtectionCompliance (bridgeArt54GearFacts c p) = .established ↔
      (c = .established ∧ p = .established)) ∧
      (art54GeneralProtectionCompliance (bridgeArt54GearFacts c p) = .negated ↔
        (c = .negated ∨ p = .negated)) := by
  cases c <;> cases p <;> decide

/-- 两套模型在桥接槽位下**同时**输出成立的全称充要：五个被读取对齐槽位（安法侧 `u、p、s、e` 与劳动法侧 `c`）
全部确认成立，而非单侧成立即可互推。 -/
theorem bridge_both_general_established_iff (u p s e c : FactStatus) :
    (personalProtection.expected u p s e = .established ∧
      art54GeneralProtectionCompliance (bridgeArt54GearFacts c p) = .established) ↔
      (u = .established ∧ c = .established ∧ p = .established ∧ s = .established ∧ e = .established) := by
  cases u <;> cases p <;> cases s <;> cases e <;> cases c <;> decide

/-- 在劳动法侧安全卫生条件槽 `c` 已确认成立的前提下，安法第 45 条全程合规蕴含劳动法第 54 条一般防护合规；
该方向是有前提的单向蕴含而非全域等价。 -/
theorem bridge_ws_established_imp_art54_general_when_conditions (u p s e c : FactStatus) :
    (c = .established ∧ personalProtection.expected u p s e = .established) →
      art54GeneralProtectionCompliance (bridgeArt54GearFacts c p) = .established := by
  cases u <;> cases p <;> cases s <;> cases e <;> cases c <;> decide

/-- 用品与监督教育维度差异（固定适用前提 `u`、共同用品槽 `p`、劳动法条件槽 `c` 均成立）：此时劳动法第 54 条
一般防护恒判成立，而安法第 45 条输出否定当且仅当监督佩戴或教育佩戴至少一项明确否定；对全部 9 种 `(s, e)` 组合成立。 -/
theorem bridge_art45_supervision_gap_under_art54_compliance (s e : FactStatus) :
    art54GeneralProtectionCompliance (bridgeArt54GearFacts .established .established) = .established ∧
      (personalProtection.expected .established .established s e = .negated ↔
        (s = .negated ∨ e = .negated)) := by
  cases s <;> cases e <;> decide

/-- 适用门控未确认的口径差异：当 `u` 不等于 `.established`（否定或待核）且条件与用品槽均对齐为成立时，安法第 45 条模型
因自带 `scope` 门控返回 `.undetermined`，而劳动法第 54 条一般防护函数无此门控参数仍返回 `.established`，两侧输出不等。 -/
theorem bridge_scope_unconfirmed_diverges_when_art54_compliant (u s e : FactStatus) :
    u ≠ .established →
      (personalProtection.expected u .established s e = .undetermined ∧
        art54GeneralProtectionCompliance (bridgeArt54GearFacts .established .established) = .established ∧
        personalProtection.expected u .established s e ≠
          art54GeneralProtectionCompliance (bridgeArt54GearFacts .established .established)) := by
  cases u <;> cases s <;> cases e <;> decide

/-- 第 54 条定期体检分量与安法第 45 条用品/监督/教育维度彼此独立：定期体检成立当且仅当非职业危害岗位或已按期体检，
否定当且仅当属于职业危害岗位且未按期体检（对全部 9 种 `(haz, hc)` 组合成立）；即使安法第 45 条四项全成立，
劳动法体检维度仍独立给出成立或否定。 -/
theorem bridge_art54_healthcheck_established_and_negated_iff (haz hc : FactStatus) :
    (art54HealthCheckCompliance (bridgeArt54HealthFacts haz hc) = .established ↔
      (haz = .negated ∨ hc = .established)) ∧
      (art54HealthCheckCompliance (bridgeArt54HealthFacts haz hc) = .negated ↔
        (haz = .established ∧ hc = .negated)) ∧
      personalProtection.expected .established .established .established .established = .established := by
  cases haz <;> cases hc <;> decide

end CrossLawGearBridge

end CnLaw.Semantics.SafetyAndHygiene
