import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Social.Labor.SafetyAndHygiene
import CnLaw.Semantics.Social.SpecialEquipment.UseSafety

/-!
# 《中华人民共和国安全生产法》安全培训与上岗条件
第21条第1款第3项、第25条第1款第2项、第27至30条第1款选段。
按2021-09-01施行的修正内容定位，2026-11-06修改决定未改变所引文字。
https://www.mem.gov.cn/fw/flfgbz/fg/202107/t20210716_416558.shtml

先核同一单位内各主体的履职，再核同一人拟上岗时的限制及单位采用新事物的义务。
身份不符或未明时不判断该主体的履职。证据冲突的事实输入未定。
-/

namespace CnLaw.Semantics.WorkplaceSafety.TrainingAndEntry
open CnLaw CnLaw.Organization

/-- 主要负责人组织制定计划和实施计划，分别取证。 -/
@[legal_model] def trainingPlan : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 21 "1.3"
        "（三）组织制定并实施本单位安全生产教育和培训计划；"
     supporting := [⟨.inEdition ⟨"cn_06_016", "2021-09-01"⟩ 21 "1"
        "生产经营单位的主要负责人对本单位安全生产工作负有下列职责", .relatedProvision, "限定职责主体。"⟩]
     methods := [.literal]
     conclusion := "组织制定和实施均须落实，只有计划文件不足以证明实施。"
     scopeNote := "仅核主要负责人对本单位培训计划的履职。"
     externalFacts := ["主要负责人身份、组织制定和实施事实。"] },
   fun chief drafted implemented =>
     if chief = .established then drafted.and implemented else .undetermined⟩

theorem training_plan_evidence (c d i : FactStatus) :
    (trainingPlan.expected c d i = .established ↔
      c = .established ∧ d = .established ∧ i = .established) ∧
    (trainingPlan.expected c d i = .negated ↔
      c = .established ∧ (d = .negated ∨ i = .negated)) := by
  cases c <;> cases d <;> cases i <;> decide

/-- 每次核一家安全生产管理机构或一名安全生产管理人员自身的履职。 -/
@[legal_model] def trainingRecord :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 25 "1.2"
        "（二）组织或者参与本单位安全生产教育和培训，如实记录安全生产教育和培训情况；"
     supporting := [⟨.inEdition ⟨"cn_06_016", "2021-09-01"⟩ 25 "1"
        "生产经营单位的安全生产管理机构以及安全生产管理人员履行下列职责", .relatedProvision, "逐一核对履职主体。"⟩]
     methods := [.literal]
     conclusion := "组织、参与至少有一项，且须如实记录。"
     scopeNote := "不由个人履职推定单位已经建档。"
     externalFacts := ["主体身份、组织、参与、如实记录。"] },
   fun responsible organized joined recorded =>
     if responsible = .established then (organized.or joined).and recorded else .undetermined⟩

theorem training_record_evidence (s o j r : FactStatus) :
    (trainingRecord.expected s o j r = .established ↔
      s = .established ∧ (o = .established ∨ j = .established) ∧ r = .established) ∧
    (trainingRecord.expected s o j r = .negated ↔
      s = .established ∧ ((o = .negated ∧ j = .negated) ∨ r = .negated)) := by
  cases s <;> cases o <;> cases j <;> cases r <;> decide

/-- 只核个人。两种身份允许兼具，知识和能力分别与本单位业务比对。 -/
@[legal_model] def safetyCompetence :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 27 "1"
        "生产经营单位的主要负责人和安全生产管理人员必须具备与本单位所从事的生产经营活动相应的安全生产知识和管理能力。"
     methods := [.literal]
     conclusion := "任一身份成立即核两方面是否均相应。"
     scopeNote := "不判断主管部门考核或注册安全工程师配备。"
     externalFacts := ["主要负责人和安全生产管理人员身份、知识和管理能力与业务的匹配情况。"] },
   fun chief manager knowledge ability =>
     if chief.or manager = .established then knowledge.and ability else .undetermined⟩

theorem safety_competence_evidence (c m k a : FactStatus) :
    (safetyCompetence.expected c m k a = .established ↔
      (c = .established ∨ m = .established) ∧ k = .established ∧ a = .established) ∧
    (safetyCompetence.expected c m k a = .negated ↔
      (c = .established ∨ m = .established) ∧ (k = .negated ∨ a = .negated)) := by
  cases c <;> cases m <;> cases k <;> cases a <;> decide

/-- 即使同一人兼任两职，参与培训且如实记录也不能补足未实施的计划或欠缺的管理能力。 -/
theorem training_roles_distinct (draft organized knowledge : FactStatus) :
    trainingRecord.expected .established organized .established .established = .established ∧
    trainingPlan.expected .established draft .negated = .negated ∧
    safetyCompetence.expected .established .established knowledge .negated = .negated := by
  cases draft <;> cases organized <;> cases knowledge <;> decide

/-- 查询一般上岗禁令是否命中。合格指已经过本款教育和培训且合格。 -/
@[legal_model] def generalBar : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 28 "1"
        "未经安全生产教育和培训合格的从业人员，不得上岗作业。"
     methods := [.literal]
     conclusion := "已确认从业人员未经培训合格时命中禁令。"
     scopeNote := "不从缺少合格证明直接推定未合格，也不推定上岗许可。"
     externalFacts := ["从业人员身份、上岗前教育和培训合格情况。"] },
   fun worker passed => if worker = .established then passed.not else .undetermined⟩

theorem worker_training_bar (w p : FactStatus) :
    (generalBar.expected w p = .established ↔ w = .established ∧ p = .negated) ∧
    (generalBar.expected w p = .negated ↔ w = .established ∧ p = .established) := by
  cases w <;> cases p <;> decide

/-- 同一单位可能同时采用多项。每项核定是否属于本条所称的“新”及是否采用或使用。 -/
@[legal_model, legal_non_action] inductive Innovation where
  | process -- 新工艺
  | technology -- 新技术
  | material -- 新材料
  | equipment -- 新设备
  deriving DecidableEq

@[legal_model] def innovations : LegalModel (List Innovation) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 29 "1"
        "生产经营单位采用新工艺、新技术、新材料或者使用新设备"
     methods := [.literal]
     conclusion := "前三项查采用，设备查使用。"
     scopeNote := "不以购买设备代替使用。" },
   [.process, .technology, .material, .equipment]⟩

@[legal_model] def innovationTerms : LegalModel.EnumerationMapping innovations :=
  { entries := [("新工艺", [.process]), ("新技术", [.technology]),
                ("新材料", [.material]), ("新设备", [.equipment])] }

/-- 第一项为专门教育培训义务触发，第二项为已触发且未履行。 -/
@[legal_model] def innovationTraining :
    LegalModel (FactStatus → (Innovation → FactStatus) → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 29 "1"
        "生产经营单位采用新工艺、新技术、新材料或者使用新设备，必须了解、掌握其安全技术特性，采取有效的安全防护措施，并对从业人员进行专门的安全生产教育和培训。"
     methods := [.literal]
     conclusion := "任一情形成立即须对从业人员专门教育培训，另查有无遗漏。"
     scopeNote := "只核培训，不核技术特性掌握或防护措施。"
     externalFacts := ["生产经营单位身份、各项采用或使用情况、是否已就相关变化完成专门教育培训。"] },
   fun unit uses trained =>
     if unit = .established then
       let duty := innovations.expected.foldr (fun i acc => (uses i).or acc) .negated
       (duty, duty.and trained.not)
     else (.undetermined, .undetermined)⟩

theorem innovation_training_trigger (u : FactStatus) (f : Innovation → FactStatus) (t : FactStatus) :
    ((innovationTraining.expected u f t).1 = .established ↔
      u = .established ∧ ∃ i, f i = .established) ∧
    ((innovationTraining.expected u f t).1 = .negated ↔
      u = .established ∧ ∀ i, f i = .negated) := by
  have disj (a b : FactStatus) :
      a.or b = .established ↔ a = .established ∨ b = .established := by
    cases a <;> cases b <;> decide
  have allCases (P : Innovation → Prop) :
      (∀ i, P i) ↔ P .process ∧ P .technology ∧ P .material ∧ P .equipment :=
    ⟨fun h => ⟨h _, h _, h _, h _⟩, fun ⟨a,b,c,d⟩ i => by cases i <;> assumption⟩
  have someCase (P : Innovation → Prop) :
      (∃ i, P i) ↔ P .process ∨ P .technology ∨ P .material ∨ P .equipment := by
    constructor
    · rintro ⟨i,h⟩
      cases i <;> simp [h]
    · rintro (h|h|h|h) <;> exact ⟨_, h⟩
  cases u <;> simp [innovationTraining, innovations, disj, FactStatus.or_eq_negated_iff,
    allCases, someCase]

theorem innovation_training_scope (u : FactStatus) (hu : u ≠ .established)
    (f : Innovation → FactStatus) (t : FactStatus) :
    innovationTraining.expected u f t = (.undetermined, .undetermined) := by
  simp [innovationTraining, hu]

theorem innovation_training_omission (f : Innovation → FactStatus) (t : FactStatus) :
    ((innovationTraining.expected .established f t).2 = .established ↔
      (∃ i, f i = .established) ∧ t = .negated) ∧
    ((innovationTraining.expected .established f t).2 = .negated ↔
      (∀ i, f i = .negated) ∨ t = .established) := by
  have h := innovation_training_trigger .established f t
  simp only [true_and] at h
  change let d := (innovationTraining.expected .established f t).1
         (d.and t.not = .established ↔ _) ∧ (d.and t.not = .negated ↔ _)
  rw [← h.1, ← h.2]
  cases (innovationTraining.expected .established f t).1 <;> cases t <;> decide

/-- 仅针对已核定的特种作业人员，检查上岗前两项必要条件。 -/
@[legal_model] def specialBar : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 30 "1"
        "生产经营单位的特种作业人员必须按照国家有关规定经专门的安全作业培训，取得相应资格，方可上岗作业。"
     methods := [.literal]
     conclusion := "专门安全作业培训与相应资格缺一即受限。"
     scopeNote := "只核本款限制，不从资格倒推具体培训事实。"
     externalFacts := ["特种作业人员身份、按国家有关规定经专门培训、已取得相应资格。"] },
   fun special trained qualified =>
     if special = .established then (trained.and qualified).not else .undetermined⟩

theorem special_work_bar (s t q : FactStatus) :
    (specialBar.expected s t q = .established ↔
      s = .established ∧ (t = .negated ∨ q = .negated)) ∧
    (specialBar.expected s t q = .negated ↔
      s = .established ∧ t = .established ∧ q = .established) := by
  cases s <;> cases t <;> cases q <;> decide

/-- 对同属从业人员的特种作业人员，合并两条的限制，不判断其他上岗条件。 -/
@[legal_model] def combinedBar :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := specialBar.reading.source
     supporting := [⟨generalBar.reading.source, .relatedProvision, "同为从业人员时另核一般禁令。"⟩]
     methods := [.systematic]
     conclusion := "双重身份核实后，任一条命中即受限，两条均不命中才否定这两项限制。"
     scopeNote := "身份交集未确认时只可另查单条。"
     externalFacts := ["同一人员同时属于两类主体、一般培训合格、专门培训、相应资格。"] },
   fun both passed trained qualified =>
     if both = .established then
       (generalBar.expected both passed).or (specialBar.expected both trained qualified)
     else .undetermined⟩

theorem combined_training_bar (b p t q : FactStatus) :
    (combinedBar.expected b p t q = .established ↔
      b = .established ∧ (p = .negated ∨ t = .negated ∨ q = .negated)) ∧
    (combinedBar.expected b p t q = .negated ↔
      b = .established ∧ p = .established ∧ t = .established ∧ q = .established) := by
  cases b <;> cases p <;> cases t <;> cases q <;> decide

theorem combined_training_unresolved (p t q : FactStatus) :
    combinedBar.expected .established p t q = .undetermined ↔
      p ≠ .negated ∧ t ≠ .negated ∧ q ≠ .negated ∧
      (p = .undetermined ∨ t = .undetermined ∨ q = .undetermined) := by
  cases p <;> cases t <;> cases q <;> decide

/-- 使用新设备时，即使单位已完成相应培训，也不能替代特种作业资格。 -/
theorem equipment_training_no_substitute (f : Innovation → FactStatus)
    (h : f .equipment = .established) (p t : FactStatus) :
    innovationTraining.expected .established f .established = (.established, .negated) ∧
    combinedBar.expected .established p t .negated = .established := by
  refine ⟨Prod.ext ?_ ?_, (combined_training_bar ..).1.mpr ⟨rfl, Or.inr (Or.inr rfl)⟩⟩
  · exact (innovation_training_trigger ..).1.mpr ⟨rfl, .equipment, h⟩
  · exact (innovation_training_omission ..).2.mpr (Or.inr rfl)

example : combinedBar.expected .established .established .established .negated = .established := rfl
example : combinedBar.expected .established .undetermined .established .established = .undetermined := rfl
example : innovationTraining.expected .established
    (fun i => if i = .equipment then .established else .undetermined) .negated =
    (.established, .established) := rfl

example :
    let loc := fun s : LawSource.SourceText => (s.provision.article, s.provision.paragraph)
    [trainingPlan.reading, trainingRecord.reading, safetyCompetence.reading, generalBar.reading,
     innovations.reading, innovationTraining.reading, specialBar.reading, combinedBar.reading].map
       (fun r => (loc r.source, r.supporting.map (fun s => loc s.source))) =
    [((21,"1.3"), [(21,"1")]), ((25,"1.2"), [(25,"1")]), ((27,"1"), []),
     ((28,"1"), []), ((29,"1"), []), ((29,"1"), []), ((30,"1"), []),
     ((30,"1"), [(28,"1")])] := rfl


section CrossStatuteBridge

open CnLaw.Semantics.SafetyAndHygiene

/-! ## 跨法对照：《安全生产法》第 30 条上岗限制指标与《劳动法》第 55 条义务合规模型

`specialBar`（安法第 30 条第 1 款）输出的是「是否命中上岗限制」指标（确认特种作业人员且培训或资格
未满足时返回 `.established` 表示命中限制），而劳动法侧 `art55QualificationDutyCompliance` 输出的是
「第 55 条义务是否合规」（非特种作业人群给 `.established` 表示不违反本条义务）。两者极性相反、
人群输入槽位名称不同，不能直接互换或把安法的成立误读为「合格」。本节在显式对照输入映射下用全称
定理给出精确极性对应与分歧域；不修改两侧任何既有定义。 -/

/-- 劳动法第 55 条对照输入构造：三个字段依次由主体条件 `s`、专门培训 `t`、相应资格 `q` 给出。 -/
@[legal_auxiliary "构造安法第30条上岗限制与劳动法第55条义务合规比较的劳动法侧输入"]
def bridgeArt55Facts (s t q : FactStatus) : Art55Facts :=
  { specialOperationWork := s
    specialTrainingCompleted := t
    qualificationObtained := q }

/-- 组合输出第 2 分量与第 55 条义务合规函数恒等（对任意输入）。 -/
theorem bridge_art55_assess_compliance (f : Art55Facts) :
    (art55Assess f).2 = art55QualificationDutyCompliance f := by
  rfl

/-- 确认从事特种作业时（主体输入对齐为 `.established`），劳动法侧义务合规归约为培训与资格双要件合取。 -/
theorem bridge_art55_compliance_special_eq_and (t q : FactStatus) :
    art55QualificationDutyCompliance (bridgeArt55Facts .established t q) = t.and q := by
  cases t <;> cases q <;> decide

/-- 跨法全域极性对应充要：在主体输入对齐为 `s` 时，安法「命中限制」等于劳动法「合规之否定」
当且仅当 `s` 确认成立，或 `s` 待核且培训、资格未双双确认满足（全部 27 种三值输入恰有 17 种满足）。 -/
theorem bridge_bar_eq_negated_compliance_all_inputs_iff (s t q : FactStatus) :
    specialBar.expected s t q =
        (art55QualificationDutyCompliance (bridgeArt55Facts s t q)).not ↔
      (s = .established ∨
        (s = .undetermined ∧ (t ≠ .established ∨ q ≠ .established))) := by
  cases s <;> cases t <;> cases q <;> decide

/-- 组合输出分量上的同一全域极性对应充要。 -/
theorem bridge_assess_eq_composite_all_inputs_iff (s t q : FactStatus) :
    specialBar.expected s t q =
        (art55Assess (bridgeArt55Facts s t q)).2.not ↔
      (s = .established ∨
        (s = .undetermined ∧ (t ≠ .established ∨ q ≠ .established))) :=
  bridge_bar_eq_negated_compliance_all_inputs_iff s t q

/-- 确认属于特种作业时，安法限制指标与劳动法合规严格互为否定（全 9 种培训/资格组合成立）。 -/
theorem bridge_bar_is_not_compliance_when_special (t q : FactStatus) :
    specialBar.expected .established t q =
      (art55QualificationDutyCompliance (bridgeArt55Facts .established t q)).not := by
  cases t <;> cases q <;> decide

/-- 确认特种作业身份下的双向等价：安法不命中限制当且仅当劳动法第 55 条合规；
安法命中限制当且仅当劳动法第 55 条不合规。 -/
theorem bridge_bar_compliance_two_way_iff (t q : FactStatus) :
    (specialBar.expected .established t q = .negated ↔
      art55QualificationDutyCompliance (bridgeArt55Facts .established t q) = .established) ∧
    (specialBar.expected .established t q = .established ↔
      art55QualificationDutyCompliance (bridgeArt55Facts .established t q) = .negated) := by
  cases t <;> cases q <;> decide

/-- 确认特种作业身份下，安法不命中上岗限制当且仅当劳动法侧培训与资格双要件满足（双要件逐一相接）。 -/
theorem bridge_no_bar_iff_both_requirements (t q : FactStatus) :
    specialBar.expected .established t q = .negated ↔
      art55BothRequirementsMet (bridgeArt55Facts .established t q) = .established := by
  cases t <;> cases q <;> decide

/-- 安法命中限制当且仅当劳动法侧双要件不满足（否定端直接对接）。 -/
theorem bridge_bar_established_iff_both_negated (t q : FactStatus) :
    specialBar.expected .established t q = .established ↔
      art55BothRequirementsMet (bridgeArt55Facts .established t q) = .negated := by
  cases t <;> cases q <;> decide

/-- 非特种作业身份（对齐输入否定）下的指标差异：劳动法侧第 55 条义务合规给成立，而安法限制命中
指标模型因只核特种作业限制而保守返回待核（全部 9 种培训/资格组合成立；属模型口径差异非规范冲突）。 -/
theorem bridge_non_special_metric_difference (t q : FactStatus) :
    art55QualificationDutyCompliance (bridgeArt55Facts .negated t q) = .established ∧
      specialBar.expected .negated t q = .undetermined := by
  cases t <;> cases q <;> decide

/-- 极性误读可达反例：培训与资格均明确否定的特种作业人员，安法输出 `.established`（命中限制）而
劳动法合规输出 `.negated`（不合规）；若把安法 `.established` 直接当作「合规通过」即得相反结论。 -/
theorem bridge_polarity_misread_witness :
    specialBar.expected .established .negated .negated = .established ∧
      (art55Assess (bridgeArt55Facts .established .negated .negated)).2 = .negated := by
  decide

end CrossStatuteBridge

section CrossModelSafetyBarBridge

open CnLaw.Semantics.SpecialEquipment.UseSafety (stop)

/-! ## 跨法跨模型对照：一般上岗培训禁令 `generalBar` 与特种设备检验续用禁令 `stop` 的接口语义边界

本模块 `generalBar` 建模《安全生产法》（`cn_06_016`，模型版别键 `2021-09-01`）第 28 条第 1 款末句
「未经安全生产教育和培训合格的从业人员，不得上岗作业」，第 1 参 `worker` 是从业人员主体适用门控，
非 `.established` 一律保守返回 `.undetermined`，第 2 参 `passed` 为培训合格事实。
既有 `SpecialEquipment.UseSafety.stop` 建模《特种设备安全法》（`cn_06_022`，模型版别键 `2013-06-29`，
2014-01-01 施行文本）第 40 条第 3 款「未经定期检验或者检验不合格的特种设备，不得继续使用」，
第 1 参 `inspected` 是「是否已检验」的事实槽而非身份门控，且对「未检却给出确定检验结果」的冲突证据
防御性返回 `.undetermined`。两个模型输出都以 `.established` 表示禁令命中、`.negated` 表示不命中。

本段仅新增纯定理，不加辅助定义、不改写任一模型或投影、不新增覆盖分片：精确刻画把同一对三值输入
同时代入两个模型时的全域关系（9 组中 8 组输出相等）与唯一分歧格，警示下游切勿把主体适用门控与
「已检验事实」两个不同语义槽不经说明直接互换。条文版别与合格标准差异由外部按各法源核定。
-/

/-- `generalBar` 函数体展开：主体门控确认时取培训合格的强克莱尼否定，否则保守返回待核。 -/
theorem bridge_general_bar_reduce (u p : FactStatus) :
    generalBar.expected u p = (if u = .established then p.not else .undetermined) := by
  cases u <;> cases p <;> decide

/-- `stop` 模型成立与否定的双充要：成立覆盖「未检且无结果」与「已检不合格」两路，否定须已检且检验合格。 -/
theorem bridge_stop_established_and_negated_iff (i p : FactStatus) :
    (stop.expected i p = .established ↔
      ((i = .negated ∧ p = .undetermined) ∨ (i = .established ∧ p = .negated))) ∧
      (stop.expected i p = .negated ↔ (i = .established ∧ p = .established)) := by
  cases i <;> cases p <;> decide

/-- `generalBar` 输出待核的全称充要：主体适用门控未确认成立，或培训合格结果本身待核。 -/
theorem bridge_general_bar_undetermined_iff (u p : FactStatus) :
    generalBar.expected u p = .undetermined ↔
      (u ≠ .established ∨ p = .undetermined) := by
  cases u <;> cases p <;> decide

/-- `stop` 输出待核的全称充要：结果待核但并非明确未检（含已检结果未明或检验状态待核），
或结果确定但并非明确已检（含未检却报确定结果的证据冲突、或检验状态待核）。 -/
theorem bridge_stop_undetermined_iff (i p : FactStatus) :
    stop.expected i p = .undetermined ↔
      ((i ≠ .negated ∧ p = .undetermined) ∨ (i ≠ .established ∧ p ≠ .undetermined)) := by
  cases i <;> cases p <;> decide

/-- 将同一对输入 `(x, p)` 分别代入两模型时的全域相等充要：首参 `x` 非 `.negated`，
或结果 `p` 非 `.undetermined`；全部 9 组三值组合中恰有 8 组相等，唯一排除 `.negated` 配 `.undetermined`。 -/
theorem bridge_aligned_first_arg_eq_iff (x p : FactStatus) :
    generalBar.expected x p = stop.expected x p ↔
      (x ≠ .negated ∨ p ≠ .undetermined) := by
  cases x <;> cases p <;> decide

/-- 首参同为 `.established`（身份确认成立或已检验成立）时，两模型在全部 3 种合格输入下输出恒等（均化简为 `p.not`）。 -/
theorem bridge_aligned_established_first_arg_eq (p : FactStatus) :
    generalBar.expected .established p = stop.expected .established p := by
  cases p <;> decide

/-- 首参同为 `.undetermined`（主体待核或检验状态待核）时，两模型在全部 3 种合格输入下均保守返回 `.undetermined`。 -/
theorem bridge_aligned_pending_first_arg_eq (p : FactStatus) :
    generalBar.expected .undetermined p = stop.expected .undetermined p := by
  cases p <;> decide

/-- 首参同为 `.negated` 时两模型输出不等的精确条件：仅当第 2 参合格结果为 `.undetermined` 时不等；
`p` 为 `.negated` 或 `.established` 时两模型反而同给 `.undetermined`（后者因 `stop` 的证据冲突防御）。 -/
theorem bridge_negated_first_arg_ne_iff (p : FactStatus) :
    (generalBar.expected .negated p ≠ stop.expected .negated p) ↔
      p = .undetermined := by
  cases p <;> decide

/-- 唯一对齐分歧格的闭式可达见证：首参 `.negated` 且合格结果待核时，`generalBar` 返回 `.undetermined`，
`stop` 返回 `.established`（明确未检即命中禁用），二者严格不等。 -/
theorem bridge_sole_divergence_witness :
    generalBar.expected .negated .undetermined = .undetermined ∧
      stop.expected .negated .undetermined = .established ∧
      generalBar.expected .negated .undetermined ≠ stop.expected .negated .undetermined := by
  decide

/-- 级联误喂风险定理：若把 `stop` 对「未检且结果待核」给出的禁令命中输出 `.established` 直接当作
`generalBar` 的主体适用门控输入，会意外打开主体门控，使 `generalBar` 退化为只看第 2 参合格状态取 `.not`（对任意 `p` 成立）。 -/
theorem bridge_reverse_misfeed_output_as_gate (p : FactStatus) :
    generalBar.expected (stop.expected .negated .undetermined) p = p.not := by
  cases p <;> decide

end CrossModelSafetyBarBridge

end CnLaw.Semantics.WorkplaceSafety.TrainingAndEntry
