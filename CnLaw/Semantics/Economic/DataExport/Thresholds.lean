import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Interpretation

/-!
# 数据出境三道人数门槛：边界、跨年清零与敏感信息吸收

本模块对现行数据出境人数门槛作精确自然数建模，证明四件事：门槛划分完备互斥；临界值上
一人之差即切换办理路径；2024 年规定相对 2022 年办法的同量级门槛位移恰为两段区间（仅限
敏感人数为零的对照域）；第五条第四项与第八条在敏感个人信息上互为循环豁免，形成两种并列
读法。

规范依据（官方公布文本，逐字核对见 `docs/topics/economic/data-export-thresholds.md`）：

1. 《促进和规范数据跨境流动规定》（国家互联网信息办公室令第 16 号，2024-03-22 公布并施行）
   第五条第四项、第七条第二项、第八条、第九条、第十三条；
2. 《网络数据安全管理条例》（国务院令第 790 号，2025-01-01 施行）第三十五条、第三十七条；
3. 《数据出境安全评估办法》（国家互联网信息办公室令第 11 号，2022-09-01 施行）第四条、第十二条；
4. 《个人信息出境标准合同办法》（国家互联网信息办公室令第 13 号，2023-06-01 施行）第四条、第七条。

《民法典》第一千二百五十九条为“以上／不满”提供含本数口径。计数一律为自然数（人）。
零 `sorry`、零 `native_decide`、零自定义公理。
-/

namespace CnLaw.Semantics.DataExport

open CnLaw CnLaw.Interpretation

@[legal_auxiliary "纯自然数大小关系辅助引理"]
private theorem not_ge_of_lt {a b : Nat} (h : a < b) : ¬ b ≤ a := by
  omega

/-- 条件不成立时，条件分支取 else 支。 -/
@[legal_auxiliary "条件分支取值的纯逻辑辅助引理"]
private theorem ite_false_of_not {p : Prop} [Decidable p] {α : Type} {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  simp [h]

/-- 条件成立时，条件分支取 then 支。 -/
@[legal_auxiliary "条件分支取值的纯逻辑辅助引理"]
private theorem ite_true_of {p : Prop} [Decidable p] {α : Type} {a b : α} (h : p) :
    (if p then a else b) = a := by
  simp [h]

@[legal_auxiliary "布尔值不等于真即等于假的纯布尔辅助引理"]
private theorem bool_false_of_not_true (b : Bool) (h : ¬ b = true) : b = false := by
  cases b
  · rfl
  · exact absurd rfl h

/-! ## 一、门槛常量 -/

/-- 第五条第四项：累计出境不满十万人（不含敏感个人信息）。 -/
@[legal_model] def exemptCeiling : Nat := 100000

/-- 第七条第二项：累计出境一百万人以上（不含敏感个人信息）。 -/
@[legal_model] def assessmentFloor : Nat := 1000000

/-- 第七条第二项：累计出境一万人以上敏感个人信息。 -/
@[legal_model] def sensitiveAssessmentFloor : Nat := 10000

/-- 2022 年办法第四条第二项的基数：处理一百万人以上个人信息。 -/
@[legal_model] def heldFloor : Nat := 1000000

/-! ## 二、《民法典》第一千二百五十九条的含本数口径 -/

/-- “以上”含本数。 -/
@[legal_model] def atLeast (n threshold : Nat) : Prop := threshold ≤ n

/-- “不满”不含本数。 -/
@[legal_model] def lessThan (n threshold : Nat) : Prop := n < threshold

/-- 同一门槛上“以上”与“不满”恰好互补：临界值只落入一侧，既不重复也不留空。 -/
theorem atLeast_iff_not_lessThan (n threshold : Nat) :
    atLeast n threshold ↔ ¬ lessThan n threshold := by
  unfold atLeast lessThan
  omega

/-- 临界值本身属于“以上”，不属于“不满”。 -/
theorem boundary_inclusive (threshold : Nat) :
    atLeast threshold threshold ∧ ¬ lessThan threshold threshold := by
  unfold atLeast lessThan
  omega

/-! ## 三、情形与分支 -/

/-- 一个年度累计下的出境情形。`importantData` 指已被主管部门告知或者公开发布为重要数据，
与处理者自行识别、申报的状态分开（条例第三十七条第二句、2024 年规定第二条）。 -/
@[legal_model] structure Facts where
  /-- 是否关键信息基础设施运营者。 -/
  ciio : Bool
  /-- 出境数据是否属于已被告知或者公开发布的重要数据；告知或公布状态由外部核实，
  不由本模型判定。 -/
  importantData : Bool
  /-- 本次是否向境外提供个人信息；与重要数据出境分开表达。 -/
  providesPersonalInfo : Bool
  /-- 是否属于第三条、第四条、第五条第一至三项、第六条等优先适用的免予办理情形（外部核实；
  第五条第四项的人数豁免由下方非敏感人数分支处理，并核对第五条首句的提供个人信息前提）。 -/
  exceptionApplies : Bool := false
  /-- 自当年 1 月 1 日起累计出境的非敏感个人信息人数。 -/
  nonSensitive : Nat
  /-- 自当年 1 月 1 日起累计出境的敏感个人信息人数。 -/
  sensitive : Nat
  /-- 处理的个人信息人数（2022 年办法第四条第二项的基数）。 -/
  held : Nat
  deriving DecidableEq, Repr

/-- 非关键信息基础设施运营者、且不含重要数据的普通情形。测试辅助构造器按出境人数是否大于
零填写 `providesPersonalInfo`；需要测试“未提供个人信息但人数或持有量为正”时用记录更新显式覆盖。 -/
@[legal_auxiliary "由三个计数构造普通非关键信息基础设施运营者、不含重要数据事实的测试辅助构造器"]
def ordinary (nonSensitive sensitive held : Nat) : Facts :=
  { ciio := false, importantData := false
    providesPersonalInfo := decide (0 < nonSensitive ∨ 0 < sensitive)
    exceptionApplies := false
    nonSensitive := nonSensitive, sensitive := sensitive, held := held }

/-- 三条法定办理路径及无适用义务状态：免予办理、订立标准合同或通过认证、申报安全评估，
以及本次缺乏相应适用前提的状态（例如关键信息基础设施运营者未提供个人信息或重要数据，
或普通处理者本次未向境外提供个人信息而不符合第五条首句的免办前提）。`.noObligation`
只描述第七条评估、第八条标准合同/认证及第五条第四项人数路径本次不适用的状态，不等同于
第三条至第六条的法定豁免。 -/
@[legal_model, legal_non_action] inductive Regime where
  | exempt
  | standardContract
  | assessment
  | noObligation
  deriving DecidableEq, Repr, Inhabited

attribute [legal_auxiliary "无适用义务状态，仅表示第七条评估、第八条标准合同或认证及第五条第四项人数路径本次缺乏适用前提或主体范围外，不对应原文词项且不是法定豁免"] Regime.noObligation

/-- 三条法定办理路径的原文词项与构造子映射；`Regime.noObligation` 是标记为
`legal_auxiliary` 的无适用义务状态，不对应独立原文词项，不纳入这份枚举词项映射。 -/
@[legal_model] def regimeScope : LegalModel (List Regime) :=
  ⟨{ source := ⟨⟨.pending "cac_cross_border_flows_2024" "促进和规范数据跨境流动规定",
         "2024-03-22", ArticleId.ordinary 8, "0"⟩,
       "第八条 关键信息基础设施运营者以外的数据处理者自当年1月1日起累计向境外提供10万人以上、不满100万人个人信息（不含敏感个人信息）或者不满1万人敏感个人信息的，应当依法与境外接收方订立个人信息出境标准合同或者通过个人信息保护认证。\n属于本规定第三条、第四条、第五条、第六条规定情形的，从其规定。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.pending "cac_cross_border_flows_2024" "促进和规范数据跨境流动规定",
         "2024-03-22", ArticleId.ordinary 7, "0"⟩,
       "第七条 数据处理者向境外提供数据，符合下列条件之一的，应当通过所在地省级网信部门向国家网信部门申报数据出境安全评估：\n（一）关键信息基础设施运营者向境外提供个人信息或者重要数据；\n（二）关键信息基础设施运营者以外的数据处理者向境外提供重要数据，或者自当年1月1日起累计向境外提供100万人以上个人信息（不含敏感个人信息）或者1万人以上敏感个人信息。\n属于本规定第三条、第四条、第五条、第六条规定情形的，从其规定。"⟩,
       .relatedProvision, "第七条列明申报安全评估的触发条件。"⟩,
       ⟨⟨⟨.pending "cac_cross_border_flows_2024" "促进和规范数据跨境流动规定",
         "2024-03-22", ArticleId.ordinary 5, "0"⟩,
       "第五条 数据处理者向境外提供个人信息，符合下列条件之一的，免予申报数据出境安全评估、订立个人信息出境标准合同、通过个人信息保护认证：\n（一）为订立、履行个人作为一方当事人的合同，如跨境购物、跨境寄递、跨境汇款、跨境支付、跨境开户、机票酒店预订、签证办理、考试服务等，确需向境外提供个人信息的；\n（二）按照依法制定的劳动规章制度和依法签订的集体合同实施跨境人力资源管理，确需向境外提供员工个人信息的；\n（三）紧急情况下为保护自然人的生命健康和财产安全，确需向境外提供个人信息的；\n（四）关键信息基础设施运营者以外的数据处理者自当年1月1日起累计向境外提供不满10万人个人信息（不含敏感个人信息）的。\n前款所称向境外提供的个人信息，不包括重要数据。"⟩,
       .relatedProvision, "第五条第四项规定免予办理的人数条件，并列明免予办理的表述。"⟩]
     conclusion := "办理路径分为免予办理、订立标准合同或者通过认证、申报安全评估三条。"
     scopeNote := "只映射三条办理路径，不判断告知、单独同意等附随义务。"
     assumptions := ["第三条至第八条构成现行人数门槛与豁免路径的完整分流。"]
     externalFacts := ["CIIO 身份、本次数据类型、当年累计出境人数与豁免情形。"] },
   [.exempt, .standardContract, .assessment]⟩

@[legal_model] def regimeMapping : LegalModel.EnumerationMapping regimeScope :=
  { entries := [("免予申报数据出境安全评估、订立个人信息出境标准合同、通过个人信息保护认证", [.exempt]),
                ("订立个人信息出境标准合同或者通过个人信息保护认证", [.standardContract]),
                ("申报数据出境安全评估", [.assessment])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 2024 年规定第七条两项的原始触发条件：关键信息基础设施运营者本次向境外提供个人信息
或者重要数据；非关键信息基础设施运营者向境外提供重要数据，或者累计非敏感一百万人以上、
敏感一万人以上。CIIO 分支读取本次提供个人信息的状态；本次未提供个人信息且无重要数据时，
即使往年累计人数为正也不触发第七条第一项。 -/
@[legal_model] abbrev article7Trigger (f : Facts) : Prop :=
  (f.ciio = true ∧ (f.importantData = true ∨ f.providesPersonalInfo = true)) ∨
  (f.ciio = false ∧
    (f.importantData = true ∨ sensitiveAssessmentFloor ≤ f.sensitive ∨
      assessmentFloor ≤ f.nonSensitive))

/-- 现行评估触发：排除第三条、第四条、第五条第一至三项、第六条优先适用的免予办理情形后，
符合第七条原始触发条件。 -/
@[legal_model] abbrev triggered2024 (f : Facts) : Prop :=
  f.exceptionApplies = false ∧ article7Trigger f

/-- 现行分支判定：先适用第三条、第四条、第五条第一至三项、第六条的例外（免予办理优先）；
无例外时再看是否触发评估。未触发评估且为 CIIO 时，本次未提供个人信息且无重要数据，
不属于第八条（以 CIIO 以外的数据处理者为对象）或第五条第四项（同样仅限 CIIO 以外的
数据处理者）的适用范围，单列为 `.noObligation`。对非 CIIO，非敏感累计不满十万人原本
进入第五条第四项，但第五条首句以“数据处理者向境外提供个人信息”为前提：只有本次确有
提供个人信息（`providesPersonalInfo = true`）才返回 `.exempt`，未提供的零人数非个人
数据情形同样列为 `.noObligation`；累计非敏感十万人以上仍进入第八条标准合同或者认证。 -/
@[legal_model] def regime2024 (f : Facts) : Regime :=
  if f.exceptionApplies = true then .exempt
  else if article7Trigger f then .assessment
  else if f.ciio = true then .noObligation
  else if f.nonSensitive < exemptCeiling then
    if f.providesPersonalInfo = true then .exempt else .noObligation
  else .standardContract

/-- 另一种读法：第五条第四项只免除非敏感部分，敏感个人信息即使不满一万人仍须订立标准合同
或者通过认证（第八条）。同样先适用第三条、第四条、第五条第一至三项、第六条的例外；
未触发评估且为 CIIO 时，与上一条路径相同，先回到第八条仅限非 CIIO 的主体范围，
不把该类主体送入标准合同或者认证。非 CIIO 在非敏感不满十万人分支同样核对第五条首句
的本次提供个人信息前提，未提供时返回 `.noObligation`。 -/
@[legal_model] def regime2024Separate (f : Facts) : Regime :=
  if f.exceptionApplies = true then .exempt
  else if article7Trigger f then .assessment
  else if f.ciio = true then .noObligation
  else if 0 < f.sensitive then .standardContract
  else if f.nonSensitive < exemptCeiling then
    if f.providesPersonalInfo = true then .exempt else .noObligation
  else .standardContract

/-- 2022 年办法第四条前三项在无敏感同量级对照域内的统一触发式。旧法没有“不含敏感
个人信息”的限定，而本模型没有单独输入旧统计窗口的去重总人数与敏感人数重叠关系，故
混合情形不能由本式或简单相加判断。 -/
@[legal_auxiliary "旧法第四条第一至三项仅在无敏感对照域内使用的命题式"]
abbrev oldLawTriggerNoSensitive (f : Facts) : Prop :=
  f.importantData = true ∨
    (f.providesPersonalInfo = true ∧
      (f.ciio = true ∨ heldFloor ≤ f.held ∨ exemptCeiling ≤ f.nonSensitive))

/-- 2022 年办法第四条的旧法对照入口，返回 `Option Prop`：敏感人数为零时返回 `some`
旧法触发命题；敏感人数为正时返回 `none`（不适用）。旧法没有“不含敏感个人信息”的
限定，而本模型没有单独输入旧统计窗口的去重总人数与敏感人数重叠关系，不能把非敏感
人数当作旧法总人数，也不能简单相加，故对混合输入不给出真假判断。第一项的重要数据
出境单独处理；第二、三项要求本次向境外提供个人信息，仅有处理规模或 CIIO 身份不足
以触发。第三项原文只写“十万人个人信息”“一万人敏感个人信息”，未加“以上”或
“不满”，本模块按门槛十万人以上理解，口径说明见专题笔记。 -/
@[legal_model] def triggered2022 (f : Facts) : Option Prop :=
  if f.sensitive = 0 then some (oldLawTriggerNoSensitive f) else none

/-! ## 四、分支划分完备互斥 -/

/-- 触发评估当且仅当不存在优先适用的例外且符合第七条两项情形。 -/
theorem regime2024_assessment_iff (f : Facts) :
    regime2024 f = .assessment ↔ triggered2024 f := by
  constructor
  · intro h
    unfold regime2024 at h
    by_cases he : f.exceptionApplies = true
    · rw [ite_true_of he] at h; simp at h
    · have hef : f.exceptionApplies = false := bool_false_of_not_true f.exceptionApplies he
      rw [ite_false_of_not he] at h
      by_cases hr : article7Trigger f
      · rw [ite_true_of hr] at h
        exact ⟨hef, hr⟩
      · rw [ite_false_of_not hr] at h
        by_cases hc : f.ciio = true
        · rw [ite_true_of hc] at h; simp at h
        · rw [ite_false_of_not hc] at h
          by_cases h2 : f.nonSensitive < exemptCeiling
          · rw [ite_true_of h2] at h
            split at h <;> simp at h
          · rw [ite_false_of_not h2] at h; simp at h
  · rintro ⟨hef, hr⟩
    unfold regime2024
    have he : ¬ f.exceptionApplies = true := by simp [hef]
    rw [ite_false_of_not he, ite_true_of hr]

/-- 免予办理当且仅当存在优先适用的第三至六条例外，或者非 CIIO 未触发评估、本次确有向
境外提供个人信息且非敏感累计不满十万人。CIIO 未触发评估时另列 `.noObligation`；
普通处理者未提供个人信息的零人数非个人数据也不套用第五条首句不成立的免办。 -/
theorem regime2024_exempt_iff (f : Facts) :
    regime2024 f = .exempt ↔
      f.exceptionApplies = true ∨
        (¬ triggered2024 f ∧ f.ciio = false ∧ f.providesPersonalInfo = true ∧
          f.nonSensitive < exemptCeiling) := by
  constructor
  · intro h
    unfold regime2024 at h
    by_cases he : f.exceptionApplies = true
    · exact Or.inl he
    · have hef : f.exceptionApplies = false := bool_false_of_not_true f.exceptionApplies he
      rw [ite_false_of_not he] at h
      by_cases hr : article7Trigger f
      · rw [ite_true_of hr] at h; simp at h
      · rw [ite_false_of_not hr] at h
        have hnt : ¬ triggered2024 f := by unfold triggered2024; simp [hef, hr]
        by_cases hc : f.ciio = true
        · rw [ite_true_of hc] at h; simp at h
        · have hcf : f.ciio = false := bool_false_of_not_true f.ciio hc
          rw [ite_false_of_not hc] at h
          by_cases h2 : f.nonSensitive < exemptCeiling
          · rw [ite_true_of h2] at h
            by_cases hp : f.providesPersonalInfo = true
            · rw [ite_true_of hp] at h
              exact Or.inr ⟨hnt, hcf, hp, h2⟩
            · rw [ite_false_of_not hp] at h; simp at h
          · rw [ite_false_of_not h2] at h; simp at h
  · rintro (he | ⟨hnt, hcf, hp, h2⟩)
    · unfold regime2024
      rw [ite_true_of he]
    · by_cases he : f.exceptionApplies = true
      · unfold regime2024
        rw [ite_true_of he]
      · have hef : f.exceptionApplies = false := bool_false_of_not_true f.exceptionApplies he
        have hnr : ¬ article7Trigger f := by
          intro hr
          exact hnt ⟨hef, hr⟩
        have hc : ¬ f.ciio = true := by simp [hcf]
        unfold regime2024
        rw [ite_false_of_not he, ite_false_of_not hnr, ite_false_of_not hc,
          ite_true_of h2, ite_true_of hp]

/-- 适用标准合同或者认证当且仅当没有优先适用的例外、未触发评估、属于非 CIIO 且非敏感
累计已达十万人。第八条以关键信息基础设施运营者以外的数据处理者为对象。 -/
theorem regime2024_standardContract_iff (f : Facts) :
    regime2024 f = .standardContract ↔
      f.exceptionApplies = false ∧ ¬ triggered2024 f ∧ f.ciio = false ∧
        exemptCeiling ≤ f.nonSensitive := by
  constructor
  · intro h
    unfold regime2024 at h
    by_cases he : f.exceptionApplies = true
    · rw [ite_true_of he] at h; simp at h
    · have hef : f.exceptionApplies = false := bool_false_of_not_true f.exceptionApplies he
      rw [ite_false_of_not he] at h
      by_cases hr : article7Trigger f
      · rw [ite_true_of hr] at h; simp at h
      · rw [ite_false_of_not hr] at h
        have hnt : ¬ triggered2024 f := by unfold triggered2024; simp [hef, hr]
        by_cases hc : f.ciio = true
        · rw [ite_true_of hc] at h; simp at h
        · have hcf : f.ciio = false := bool_false_of_not_true f.ciio hc
          rw [ite_false_of_not hc] at h
          by_cases h2 : f.nonSensitive < exemptCeiling
          · rw [ite_true_of h2] at h
            split at h <;> simp at h
          · rw [ite_false_of_not h2] at h
            have h3 : exemptCeiling ≤ f.nonSensitive := by omega
            exact ⟨hef, hnt, hcf, h3⟩
  · rintro ⟨hef, hnt, hcf, h3⟩
    have he : ¬ f.exceptionApplies = true := by simp [hef]
    have hnr : ¬ article7Trigger f := by
      intro hr
      exact hnt ⟨hef, hr⟩
    have hc : ¬ f.ciio = true := by simp [hcf]
    have h2 : ¬ f.nonSensitive < exemptCeiling := by omega
    unfold regime2024
    rw [ite_false_of_not he, ite_false_of_not hnr, ite_false_of_not hc, ite_false_of_not h2]

/-- 无适用义务状态当且仅当没有优先适用的例外、未触发评估，且本次未向境外提供个人信息，
并且属于以下两种情形之一：主体为 CIIO（不适用第八条标准合同或认证及第五条第四项人数
豁免的主体范围），或者非 CIIO 的非敏感累计不满十万人但第五条首句的提供个人信息前提
不成立。该状态只表示上述办理路径无适用义务，不是第三条至第六条的法定豁免。 -/
theorem regime2024_noObligation_iff (f : Facts) :
    regime2024 f = .noObligation ↔
      f.exceptionApplies = false ∧ ¬ triggered2024 f ∧
        (f.ciio = true ∨
          (f.providesPersonalInfo = false ∧ f.nonSensitive < exemptCeiling)) := by
  constructor
  · intro h
    unfold regime2024 at h
    by_cases he : f.exceptionApplies = true
    · rw [ite_true_of he] at h; simp at h
    · have hef : f.exceptionApplies = false := bool_false_of_not_true f.exceptionApplies he
      rw [ite_false_of_not he] at h
      by_cases hr : article7Trigger f
      · rw [ite_true_of hr] at h; simp at h
      · rw [ite_false_of_not hr] at h
        have hnt : ¬ triggered2024 f := by unfold triggered2024; simp [hef, hr]
        by_cases hc : f.ciio = true
        · rw [ite_true_of hc] at h
          exact ⟨hef, hnt, Or.inl hc⟩
        · rw [ite_false_of_not hc] at h
          by_cases h2 : f.nonSensitive < exemptCeiling
          · rw [ite_true_of h2] at h
            by_cases hp : f.providesPersonalInfo = true
            · rw [ite_true_of hp] at h; simp at h
            · have hpf : f.providesPersonalInfo = false :=
                bool_false_of_not_true f.providesPersonalInfo hp
              exact ⟨hef, hnt, Or.inr ⟨hpf, h2⟩⟩
          · rw [ite_false_of_not h2] at h; simp at h
  · rintro ⟨hef, hnt, hcase⟩
    have he : ¬ f.exceptionApplies = true := by simp [hef]
    have hnr : ¬ article7Trigger f := by
      intro hr
      exact hnt ⟨hef, hr⟩
    unfold regime2024
    rw [ite_false_of_not he, ite_false_of_not hnr]
    by_cases hc : f.ciio = true
    · rw [ite_true_of hc]
    · rw [ite_false_of_not hc]
      rcases hcase with hct | ⟨hp, h2⟩
      · exact absurd hct hc
      · rw [ite_true_of h2]
        rw [ite_false_of_not (p := f.providesPersonalInfo = true) (by simp [hp])]

/-- 分列读法下的无适用义务状态：没有优先例外、未触发评估且本次未提供个人信息，并且要么
属于 CIIO，要么属于非 CIIO 且敏感人数为零、非敏感累计不满十万人、第五条首句的提供
个人信息前提不成立。 -/
theorem regime2024Separate_noObligation_iff (f : Facts) :
    regime2024Separate f = .noObligation ↔
      f.exceptionApplies = false ∧ ¬ triggered2024 f ∧
        (f.ciio = true ∨
          (f.providesPersonalInfo = false ∧ f.sensitive = 0 ∧
            f.nonSensitive < exemptCeiling)) := by
  constructor
  · intro h
    unfold regime2024Separate at h
    by_cases he : f.exceptionApplies = true
    · rw [ite_true_of he] at h; simp at h
    · have hef : f.exceptionApplies = false := bool_false_of_not_true f.exceptionApplies he
      rw [ite_false_of_not he] at h
      by_cases hr : article7Trigger f
      · rw [ite_true_of hr] at h; simp at h
      · rw [ite_false_of_not hr] at h
        have hnt : ¬ triggered2024 f := by unfold triggered2024; simp [hef, hr]
        by_cases hc : f.ciio = true
        · rw [ite_true_of hc] at h
          exact ⟨hef, hnt, Or.inl hc⟩
        · rw [ite_false_of_not hc] at h
          by_cases hs : 0 < f.sensitive
          · rw [ite_true_of hs] at h; simp at h
          · rw [ite_false_of_not hs] at h
            have hs0 : f.sensitive = 0 := by omega
            by_cases h2 : f.nonSensitive < exemptCeiling
            · rw [ite_true_of h2] at h
              by_cases hp : f.providesPersonalInfo = true
              · rw [ite_true_of hp] at h; simp at h
              · have hpf : f.providesPersonalInfo = false :=
                  bool_false_of_not_true f.providesPersonalInfo hp
                exact ⟨hef, hnt, Or.inr ⟨hpf, hs0, h2⟩⟩
            · rw [ite_false_of_not h2] at h; simp at h
  · rintro ⟨hef, hnt, hcase⟩
    have he : ¬ f.exceptionApplies = true := by simp [hef]
    have hnr : ¬ article7Trigger f := by
      intro hr
      exact hnt ⟨hef, hr⟩
    unfold regime2024Separate
    rw [ite_false_of_not he, ite_false_of_not hnr]
    by_cases hc : f.ciio = true
    · rw [ite_true_of hc]
    · rw [ite_false_of_not hc]
      rcases hcase with hct | ⟨hp, hs0, h2⟩
      · exact absurd hct hc
      · have hs : ¬ 0 < f.sensitive := by omega
        rw [ite_false_of_not hs, ite_true_of h2]
        rw [ite_false_of_not (p := f.providesPersonalInfo = true) (by simp [hp])]

/-- 四条分支穷尽且互不重叠：任意情形恰有一条。 -/
theorem regime2024_exhaustive (f : Facts) :
    (regime2024 f = .exempt ∧
      (f.exceptionApplies = true ∨
        (¬ triggered2024 f ∧ f.ciio = false ∧ f.providesPersonalInfo = true ∧
          f.nonSensitive < exemptCeiling))) ∨
    (regime2024 f = .standardContract ∧ f.exceptionApplies = false ∧
      ¬ triggered2024 f ∧ f.ciio = false ∧ exemptCeiling ≤ f.nonSensitive) ∨
    (regime2024 f = .assessment ∧ triggered2024 f) ∨
    (regime2024 f = .noObligation ∧ f.exceptionApplies = false ∧ ¬ triggered2024 f ∧
      (f.ciio = true ∨
        (f.providesPersonalInfo = false ∧ f.nonSensitive < exemptCeiling))) := by
  rcases hr : regime2024 f with _ | _ | _ | _
  · exact Or.inl ⟨rfl, (regime2024_exempt_iff f).mp hr⟩
  · rcases (regime2024_standardContract_iff f).mp hr with ⟨he, hnt, hc, hle⟩
    exact Or.inr (Or.inl ⟨rfl, he, hnt, hc, hle⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, (regime2024_assessment_iff f).mp hr⟩))
  · rcases (regime2024_noObligation_iff f).mp hr with ⟨he, hnt, hcase⟩
    exact Or.inr (Or.inr (Or.inr ⟨rfl, he, hnt, hcase⟩))

/-! ## 五、普通情形下三条分支的判定引理 -/

/-- 非敏感累计不足十万人、敏感不足一万人且本次确有个人信息出境（至少一人）：免予办理。 -/
theorem regime_ordinary_exempt (ns s : Nat) (h1 : ns < 100000) (h2 : s < 10000)
    (hpos : 0 < ns ∨ 0 < s) :
    regime2024 (ordinary ns s 0) = .exempt := by
  rw [regime2024_exempt_iff]
  refine Or.inr ⟨?_, rfl, ?_, h1⟩
  · intro htr
    unfold triggered2024 article7Trigger at htr
    simp [ordinary, sensitiveAssessmentFloor, assessmentFloor] at htr
    omega
  · simpa [ordinary] using hpos

/-- 非敏感累计十万人以上不满一百万人、敏感不足一万人：订立标准合同或通过认证。 -/
theorem regime_ordinary_contract (ns s : Nat) (h1 : 100000 ≤ ns) (h2 : ns < 1000000)
    (h3 : s < 10000) :
    regime2024 (ordinary ns s 0) = .standardContract := by
  rw [regime2024_standardContract_iff]
  refine ⟨rfl, ?_, rfl, h1⟩
  intro htr
  unfold triggered2024 article7Trigger at htr
  simp [ordinary, sensitiveAssessmentFloor, assessmentFloor] at htr
  omega

/-- 非敏感累计一百万人以上：申报安全评估。 -/
theorem regime_ordinary_assessment (ns s : Nat) (h : 1000000 ≤ ns) :
    regime2024 (ordinary ns s 0) = .assessment := by
  rw [regime2024_assessment_iff]
  refine ⟨rfl, Or.inr ⟨rfl, Or.inr (Or.inr ?_)⟩⟩
  simpa [ordinary, assessmentFloor] using h

/-- 敏感累计一万人以上：申报安全评估。 -/
theorem regime_ordinary_assessment_sensitive (ns s : Nat) (h : 10000 ≤ s) :
    regime2024 (ordinary ns s 0) = .assessment := by
  rw [regime2024_assessment_iff]
  refine ⟨rfl, Or.inr ⟨rfl, Or.inr (Or.inl ?_)⟩⟩
  simpa [ordinary, sensitiveAssessmentFloor] using h

/-! ## 六、临界值：一人之差的分支切换 -/

/-- 非敏感累计九万九千九百九十九人：免予办理。 -/
theorem boundary_exempt_99999 : regime2024 (ordinary 99999 0 0) = .exempt :=
  regime_ordinary_exempt 99999 0 (by decide) (by decide) (by decide)

/-- 非敏感累计十万人：转入标准合同或者认证。 -/
theorem boundary_contract_100000 : regime2024 (ordinary 100000 0 0) = .standardContract :=
  regime_ordinary_contract 100000 0 (by decide) (by decide) (by decide)

/-- 非敏感累计九十九万九千九百九十九人：仍是标准合同或者认证。 -/
theorem boundary_contract_999999 : regime2024 (ordinary 999999 0 0) = .standardContract :=
  regime_ordinary_contract 999999 0 (by decide) (by decide) (by decide)

/-- 非敏感累计一百万人：转入安全评估。 -/
theorem boundary_assessment_1000000 : regime2024 (ordinary 1000000 0 0) = .assessment :=
  regime_ordinary_assessment 1000000 0 (by decide)

/-- 敏感个人信息九千九百九十九人、无非敏感出境：按第五条第四项字面落入免予办理。 -/
theorem boundary_sensitive_exempt_9999 : regime2024 (ordinary 0 9999 0) = .exempt :=
  regime_ordinary_exempt 0 9999 (by decide) (by decide) (by decide)

/-- 敏感个人信息一万人：转入安全评估。 -/
theorem boundary_sensitive_assessment_10000 :
    regime2024 (ordinary 0 10000 0) = .assessment :=
  regime_ordinary_assessment_sensitive 0 10000 (by decide)

/-- 2023 年办法第七条规定的基本期限数值：个人信息处理者自标准合同生效之日起 10 个工作日内
向所在地省级网信部门备案。该数值只表示这一项期限，不是跨流程总耗时。 -/
@[legal_model] def standardContractFilingWorkdays : Nat := 10

/-- 2022 年办法第十二条规定的基本期限数值：国家网信部门自发出书面受理通知书之日起 45 个
工作日内完成评估，情况复杂或需补充、更正材料可适当延长并告知预计延长时间。该数值只表示
这一项期限，不表示从申报到评估结束的总工作日。 -/
@[legal_model] def securityAssessmentWorkdays : Nat := 45

/-- 数据出境人数门槛的综合解释模型：同时覆盖现行两条读法、例外优先、2022 年评估触发对照、
CIIO 评估前提、两项基本工作日以及「以上／不满」的含本数口径。 -/
@[legal_model] def thresholdRule :
    LegalModel (Facts → Regime × Regime × Prop × Option Prop × Nat × Nat × Prop × Prop) :=
  ⟨{ source := ⟨⟨.pending "cac_cross_border_flows_2024" "促进和规范数据跨境流动规定",
         "2024-03-22", ArticleId.ordinary 7, "0"⟩,
       "第七条 数据处理者向境外提供数据，符合下列条件之一的，应当通过所在地省级网信部门向国家网信部门申报数据出境安全评估：\n（一）关键信息基础设施运营者向境外提供个人信息或者重要数据；\n（二）关键信息基础设施运营者以外的数据处理者向境外提供重要数据，或者自当年1月1日起累计向境外提供100万人以上个人信息（不含敏感个人信息）或者1万人以上敏感个人信息。\n属于本规定第三条、第四条、第五条、第六条规定情形的，从其规定。"⟩
     methods := [.literal, .systematic, .historical, .purposive]
     supporting := [⟨⟨⟨.pending "cac_cross_border_flows_2024" "促进和规范数据跨境流动规定",
         "2024-03-22", ArticleId.ordinary 8, "0"⟩,
       "第八条 关键信息基础设施运营者以外的数据处理者自当年1月1日起累计向境外提供10万人以上、不满100万人个人信息（不含敏感个人信息）或者不满1万人敏感个人信息的，应当依法与境外接收方订立个人信息出境标准合同或者通过个人信息保护认证。\n属于本规定第三条、第四条、第五条、第六条规定情形的，从其规定。"⟩,
       .relatedProvision, "第八条规定标准合同或者认证区间，并与第五条第四项在敏感个人信息上形成两种并列读法。"⟩,
       ⟨⟨⟨.pending "cac_cross_border_flows_2024" "促进和规范数据跨境流动规定",
         "2024-03-22", ArticleId.ordinary 5, "0"⟩,
       "第五条 数据处理者向境外提供个人信息，符合下列条件之一的，免予申报数据出境安全评估、订立个人信息出境标准合同、通过个人信息保护认证：\n（一）为订立、履行个人作为一方当事人的合同，如跨境购物、跨境寄递、跨境汇款、跨境支付、跨境开户、机票酒店预订、签证办理、考试服务等，确需向境外提供个人信息的；\n（二）按照依法制定的劳动规章制度和依法签订的集体合同实施跨境人力资源管理，确需向境外提供员工个人信息的；\n（三）紧急情况下为保护自然人的生命健康和财产安全，确需向境外提供个人信息的；\n（四）关键信息基础设施运营者以外的数据处理者自当年1月1日起累计向境外提供不满10万人个人信息（不含敏感个人信息）的。\n前款所称向境外提供的个人信息，不包括重要数据。"⟩,
       .relatedProvision, "第五条第四项规定非敏感不满十万人的免予办理情形，其与第八条的优先关系存在两种文义读法。"⟩]
     conclusion := "现行规则先适用第三条、第四条、第五条第一至三项、第六条的免予办理例外；无例外时按第七条触发评估（CIIO 只以本次向境外提供个人信息或者重要数据为触发条件，往年累计人数不替代本次提供状态；非 CIIO 按重要数据或累计人数门槛）。未触发评估时先看第八条的主体范围：CIIO 本次未提供个人信息且无重要数据，不在第八条（仅限 CIIO 以外处理者）及第五条第四项普通处理者人数豁免的主体范围内，单列 `.noObligation`，不当作法定豁免。对非 CIIO，第五条第四项人数豁免还以该条首句“数据处理者向境外提供个人信息”为前提：本次确有提供个人信息（providesPersonalInfo = true）时，吸收读法下非敏感不满十万人免办，分离读法下敏感个人信息一至九千九百九十九人仍须订立标准合同或通过认证；本次未提供个人信息的零人数非个人数据不满足该首句，两路均为 `.noObligation`。另保留 2022 年办法在敏感人数为零时的同量级门槛对照（混合情形由 `triggered2022` 返回 `none`，不适用）、「以上」含本数与「不满」不含本数的口径，并只比较标准合同备案 10 个工作日与安全评估 45 个工作日两项各自起算的基本期限，不推断跨流程总耗时。"
     scopeNote := "只核验人数门槛、触发评估与办理路径，不判断具体行业豁免、告知同意、认证程序或备案材料是否齐备；工作日只列各自法定期限，不计算总办理时长。`.noObligation` 仅指第七条、第八条或第五条第四项人数路径本次不适用（主体范围外或第五条首句的提供个人信息前提不成立），不等于第三条至第六条的法定豁免，也不判断其他出境义务。"
     assumptions := ["非敏感与敏感人数均为自当年 1 月 1 日起累计向境外提供的自然数人数。",
       "2022 年办法第四条第一项的重要数据出境单独判断；第二、三项以本次向境外提供个人信息（providesPersonalInfo = true）为共同前提，仅有处理规模或 CIIO 身份不触发。旧办法原文的统计窗口自上年 1 月 1 日起，与本模型当年累计字段的窗口区别保留在专题说明中，不合并为同一口径。",
       "2022 年办法第四条没有排除敏感个人信息；本模型未分别记录旧窗口的去重总人数与敏感人数重叠关系，因此旧法对照只在 sensitive = 0 的同量级情形成立，混合情形由 `triggered2022` 返回 none（不适用），不把非敏感人数当作旧法总人数。",
       "2022 年办法第四条的旧门槛按十万人以上理解，仅用于敏感人数为零的对照区间，不主张现行适用。",
       "第三条、第四条、第五条第一至三项、第六条豁免由外部核实并优先于第七条评估与第八条标准合同或认证；第五条第四项按人数分支处理，并保留第五条首句“向境外提供个人信息”的前提（providesPersonalInfo = true）。",
       "现行第七条 CIIO 分支须本次向境外提供个人信息或重要数据；本次未提供个人信息且无重要数据时，即使累计非敏感或者敏感人数为正也不触发第一项。第八条与第五条第四项均仅适用于关键信息基础设施运营者以外的数据处理者；CIIO 无优先例外且未触发第七条时返回 `.noObligation`，不送入标准合同或认证路径，也不借用普通处理者的人数豁免。非 CIIO 无优先例外、未触发第七条、非敏感不满十万人、敏感累计为零但本次未提供个人信息时，两路同样返回 `.noObligation`；若敏感累计为正且不满一万人，本次未提供时吸收读法为 `.noObligation`、分列读法仍为标准合同或认证（参见 `ordinary_sensitive_one_without_personal_export`），不把无适用义务混同于第五条第四项的法定豁免。",
       "2023 年办法第七条 10 个工作日自标准合同生效之日起由个人信息处理者备案；2022 年办法第十二条 45 个工作日自发出书面受理通知书之日起由网信部门评估且可适当延长；2024 年规定第八条允许选择认证，本模型不赋统一认证期限。",
       "第五条第四项与第八条在敏感个人信息上未定优先顺序，两种读法并列保留且分歧不被隐去。"]
     externalFacts := ["是否关键信息基础设施运营者、是否属于已被告知或者公开发布的重要数据、本次是否向境外提供个人信息、是否属于第三至六条优先适用的免予办理例外、当年累计非敏感与敏感人数、处理的个人信息人数。"] },
   fun f => (regime2024 f, regime2024Separate f, triggered2024 f, triggered2022 f,
     standardContractFilingWorkdays,
     securityAssessmentWorkdays,
     atLeast f.nonSensitive exemptCeiling,
     lessThan f.nonSensitive exemptCeiling)⟩

/-- 两项基本工作日数值：标准合同备案 10 个工作日（自合同生效日起由处理者备案）、安全评估
45 个工作日（自书面受理通知书起算且可延长）；不把它们相加为总耗时，也不为认证或免办设定
统一固定期限。 -/
theorem statutory_basic_period_values :
    standardContractFilingWorkdays = 10 ∧
      securityAssessmentWorkdays = 45 := by
  decide

/-- 非敏感累计一人之差：九十九万九千九百九十九人走标准合同或认证路径，一百万人触发评估。 -/
theorem one_person_route_cliff :
    regime2024 (ordinary 999999 0 0) = .standardContract ∧
      regime2024 (ordinary 1000000 0 0) = .assessment := by
  exact ⟨boundary_contract_999999, boundary_assessment_1000000⟩

/-- 敏感个人信息九千九百九十九人与一万人：吸收读法下分别为免予办理与评估，分离读法下
九千九百九十九人须订立标准合同或通过认证；保留两种读法的不同结论。 -/
theorem sensitive_one_person_readings_cliff :
    regime2024 (ordinary 0 9999 0) = .exempt ∧
      regime2024Separate (ordinary 0 9999 0) = .standardContract ∧
      regime2024 (ordinary 0 10000 0) = .assessment := by
  refine ⟨boundary_sensitive_exempt_9999, ?_, boundary_sensitive_assessment_10000⟩
  decide

/-- 普通非个人数据：非 CIIO、无重要数据、两类人数均为零，不触发评估。 -/
theorem ordinary_non_personal_not_triggered :
    ¬ triggered2024 (ordinary 0 0 0) := by
  unfold triggered2024 article7Trigger
  simp [ordinary, sensitiveAssessmentFloor, assessmentFloor]

/-- 第五条首句前提与两条读法的正反对照：普通主体零人数、本次未提供个人信息的非个人
数据不满足“向境外提供个人信息”前提，两路均为 `.noObligation`；仅一人真实提供时两路
均保留合法的 `.exempt`；优先例外和已修 CIIO 例保持原判。 -/
theorem ordinary_zero_no_obligation :
    (ordinary 0 0 0).providesPersonalInfo = false ∧
      ¬ triggered2024 (ordinary 0 0 0) ∧
      regime2024 (ordinary 0 0 0) = .noObligation ∧
      regime2024Separate (ordinary 0 0 0) = .noObligation ∧
      (ordinary 1 0 0).providesPersonalInfo = true ∧
      regime2024 (ordinary 1 0 0) = .exempt ∧
      regime2024Separate (ordinary 1 0 0) = .exempt ∧
      regime2024 { ordinary 1000000 0 0 with exceptionApplies := true } = .exempt ∧
      regime2024Separate { ordinary 1000000 0 0 with exceptionApplies := true } = .exempt ∧
      regime2024 { ordinary 1 0 0 with ciio := true, providesPersonalInfo := false } =
        .noObligation ∧
      regime2024Separate { ordinary 1 0 0 with ciio := true, providesPersonalInfo := false } =
        .noObligation := by
  simp [triggered2024, article7Trigger, regime2024, regime2024Separate, ordinary,
    sensitiveAssessmentFloor, assessmentFloor, exemptCeiling]

/-- 本轮说明与分支对照：`ordinary 0 1 1` 将本次提供个人信息改为假时，吸收读法因非敏感
不足十万人且未提供返回 `.noObligation`，分列读法因敏感累计一人仍返回 `.standardContract`；
只有敏感累计也为零时两路才同为 `.noObligation`。 -/
theorem ordinary_sensitive_one_without_personal_export :
    ({ ordinary 0 1 1 with providesPersonalInfo := false } : Facts).providesPersonalInfo = false ∧
      regime2024 { ordinary 0 1 1 with providesPersonalInfo := false } = .noObligation ∧
      regime2024Separate { ordinary 0 1 1 with providesPersonalInfo := false } = .standardContract ∧
      regime2024 { ordinary 0 0 1 with providesPersonalInfo := false } = .noObligation ∧
      regime2024Separate { ordinary 0 0 1 with providesPersonalInfo := false } = .noObligation := by
  simp [article7Trigger, regime2024, regime2024Separate, ordinary,
    sensitiveAssessmentFloor, assessmentFloor, exemptCeiling]

/-- CIIO 未向境外提供个人信息或重要数据：不触发第七条第一项。 -/
theorem ciio_without_personal_or_important_not_triggered :
    ¬ triggered2024 { ordinary 0 0 0 with ciio := true } := by
  unfold triggered2024 article7Trigger
  simp [ordinary, sensitiveAssessmentFloor, assessmentFloor]

/-- CIIO 向境外提供一人个人信息：触发评估。 -/
theorem ciio_one_person_triggers :
    triggered2024 { ordinary 1 0 0 with ciio := true } := by
  unfold triggered2024 article7Trigger
  simp [ordinary, sensitiveAssessmentFloor, assessmentFloor]

/-- CIIO 向境外提供重要数据：即使两类人数为零也触发评估。 -/
theorem ciio_important_data_triggers :
    triggered2024 { ordinary 0 0 0 with ciio := true, importantData := true } := by
  unfold triggered2024 article7Trigger
  simp [ordinary, sensitiveAssessmentFloor, assessmentFloor]

/-- 综合入口 `thresholdRule.expected` 的两条办理路径与触发行分别等于独立定义；旧法
对照使用带适用域的 `triggered2022`，敏感人数为正时返回 `none`。 -/
theorem thresholdRule_expected_eq (f : Facts) :
    thresholdRule.expected f =
      (regime2024 f, regime2024Separate f, triggered2024 f, triggered2022 f,
        standardContractFilingWorkdays, securityAssessmentWorkdays,
        atLeast f.nonSensitive exemptCeiling, lessThan f.nonSensitive exemptCeiling) := by
  unfold thresholdRule
  rfl

/-- 固定累计人数为一人时，翻转本次是否提供个人信息的 CIIO 事实：两条路径与触发行同步变化，
未提供时落入 `.noObligation`（不借用普通处理者的免办或标准合同路径）。 -/
theorem ciio_current_export_flips_paths_and_trigger :
    ¬ triggered2024 { ordinary 1 0 0 with ciio := true, providesPersonalInfo := false } ∧
      regime2024 { ordinary 1 0 0 with ciio := true, providesPersonalInfo := false } = .noObligation ∧
      regime2024Separate { ordinary 1 0 0 with ciio := true, providesPersonalInfo := false } = .noObligation ∧
      triggered2024 { ordinary 1 0 0 with ciio := true, providesPersonalInfo := true } ∧
      regime2024 { ordinary 1 0 0 with ciio := true, providesPersonalInfo := true } = .assessment ∧
      regime2024Separate { ordinary 1 0 0 with ciio := true, providesPersonalInfo := true } = .assessment := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [triggered2024, article7Trigger, regime2024, regime2024Separate, ordinary,
      sensitiveAssessmentFloor, assessmentFloor]

/-- 审查反例一：CIIO 累计非敏感十万人、本次未提供个人信息且无重要数据，两条路径均为
`.noObligation`，不得进入第八条标准合同或认证；本次确有提供时两条路径均为 `.assessment`。
普通主体当年十万人且本次提供仍走标准合同或者认证，不因主体范围修订被反向删除。 -/
theorem ciio_hundred_thousand_no_obligation :
    ¬ triggered2024 { ordinary 100000 0 0 with ciio := true, providesPersonalInfo := false } ∧
      regime2024 { ordinary 100000 0 0 with ciio := true, providesPersonalInfo := false } = .noObligation ∧
      regime2024Separate { ordinary 100000 0 0 with ciio := true, providesPersonalInfo := false } = .noObligation ∧
      triggered2024 { ordinary 100000 0 0 with ciio := true, providesPersonalInfo := true } ∧
      regime2024 { ordinary 100000 0 0 with ciio := true, providesPersonalInfo := true } = .assessment ∧
      regime2024Separate { ordinary 100000 0 0 with ciio := true, providesPersonalInfo := true } = .assessment ∧
      (ordinary 100000 0 0).providesPersonalInfo = true ∧
      regime2024 (ordinary 100000 0 0) = .standardContract ∧
      regime2024Separate (ordinary 100000 0 0) = .standardContract := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [triggered2024, article7Trigger, regime2024, regime2024Separate, ordinary,
      sensitiveAssessmentFloor, assessmentFloor, exemptCeiling]

/-- 审查反例二：CIIO 累计敏感一人、非敏感零人、本次未提供个人信息且无重要数据，吸收
读法与分列读法均为 `.noObligation`，分列读法不因敏感人数正数误送标准合同或认证。 -/
theorem ciio_sensitive_one_no_obligation :
    ¬ triggered2024 { ordinary 0 1 0 with ciio := true, providesPersonalInfo := false } ∧
      regime2024 { ordinary 0 1 0 with ciio := true, providesPersonalInfo := false } = .noObligation ∧
      regime2024Separate { ordinary 0 1 0 with ciio := true, providesPersonalInfo := false } =
        .noObligation := by
  simp [triggered2024, article7Trigger, regime2024, regime2024Separate, ordinary,
    sensitiveAssessmentFloor, assessmentFloor]

/-- 主体范围修订后需保留的正例：普通主体当年十万人且本次确有提供走标准合同；CIIO 重要
数据触发评估；优先例外继续优先免办。 -/
theorem article8_scope_positive_cases_preserved :
    (ordinary 100000 0 0).providesPersonalInfo = true ∧
      regime2024 (ordinary 100000 0 0) = .standardContract ∧
      regime2024Separate (ordinary 100000 0 0) = .standardContract ∧
      triggered2024 { ordinary 0 0 0 with ciio := true, importantData := true } ∧
      regime2024 { ordinary 0 0 0 with ciio := true, importantData := true } = .assessment ∧
      regime2024Separate { ordinary 0 0 0 with ciio := true, importantData := true } = .assessment ∧
      regime2024 { ordinary 1000000 0 0 with exceptionApplies := true } = .exempt ∧
      regime2024Separate { ordinary 1000000 0 0 with exceptionApplies := true } = .exempt := by
  simp [triggered2024, article7Trigger, regime2024, regime2024Separate, ordinary,
    sensitiveAssessmentFloor, assessmentFloor, exemptCeiling]

/-- 同一 CIIO 累计人数下，未提供个人信息但存在重要数据时仍单独触发评估，两条路径同步。 -/
theorem ciio_important_data_ignores_personal_export_flag :
    triggered2024 { ordinary 1 0 0 with ciio := true, providesPersonalInfo := false, importantData := true } ∧
      regime2024 { ordinary 1 0 0 with ciio := true, providesPersonalInfo := false, importantData := true } = .assessment ∧
      regime2024Separate { ordinary 1 0 0 with ciio := true, providesPersonalInfo := false, importantData := true } = .assessment := by
  simp [triggered2024, article7Trigger, regime2024, regime2024Separate, ordinary,
    sensitiveAssessmentFloor, assessmentFloor]

/-- 非 CIIO 向境外提供一人个人信息：未触发评估，落入人数分支免予办理。 -/
theorem ordinary_one_person_not_triggered :
    ¬ triggered2024 (ordinary 1 0 0) ∧
      regime2024 (ordinary 1 0 0) = .exempt := by
  constructor
  · unfold triggered2024 article7Trigger
    simp [ordinary, sensitiveAssessmentFloor, assessmentFloor]
  · exact regime_ordinary_exempt 1 0 (by decide) (by decide) (by decide)

/-- 第三至六条免予办理例外优先：即使原始评估条件成立，例外成立时两种读法均免予办理且有效
评估触发为假。 -/
theorem exception_overrides_assessment :
    article7Trigger { ordinary 1000000 0 0 with exceptionApplies := true } ∧
      regime2024 { ordinary 1000000 0 0 with exceptionApplies := true } = .exempt ∧
      regime2024Separate { ordinary 1000000 0 0 with exceptionApplies := true } = .exempt ∧
      ¬ triggered2024 { ordinary 1000000 0 0 with exceptionApplies := true } := by
  simp [article7Trigger, triggered2024, regime2024, regime2024Separate, ordinary,
    sensitiveAssessmentFloor, assessmentFloor]

/-! ## 七、2024 年规定相对 2022 年办法的同量级门槛位移（限无敏感对照） -/

/-- 旧法对照的适用边界：入口结果仅在敏感人数为零时非空；敏感人数为正时返回 `none`
（不适用），例如旧窗口非敏感九万九千九百九十九人、敏感一人时不对旧法作真假判断，
也不把两类人数简单相加或直接拿非敏感人数代替旧法总人数。 -/
theorem triggered2022_not_none_iff (f : Facts) :
    triggered2022 f ≠ none ↔ f.sensitive = 0 := by
  unfold triggered2022
  by_cases hs : f.sensitive = 0 <;> simp [hs]

/-- 审查给出的旧法混合双例：非敏感 99999、敏感 1、持有 100000 时旧法对照返回 `none`，
不判断触发与否；敏感为零时对照入口才可用。敏感性为正的这组事实不再进入旧法通用
真假判断。 -/
theorem old_law_comparison_not_applicable_mixed :
    triggered2022 (ordinary 99999 1 100000) = none ∧
      triggered2022 (ordinary 99999 0 100000) ≠ none := by
  constructor <;> simp [triggered2022, ordinary]

/-- 在无敏感同量级对照域内代入两部规范，结论不同的情形恰为两段：十万人以上不满一百万人；
以及出境人数不足十万人但持有个人信息已达一百万人。比较以本次确实向境外提供个人信息为前提；
旧办法原文的统计窗口自上年 1 月 1 日起，新规定自当年 1 月 1 日起，这两个窗口不在本定理中
合并为同一口径；比较域由 `hs : f.sensitive = 0` 限定，混合情形的入口结果为 `none`。 -/
theorem superseded_zone (f : Facts) (hc : f.ciio = false) (hi : f.importantData = false)
    (hp : f.providesPersonalInfo = true)
    (hs : f.sensitive = 0) (he : f.exceptionApplies = false) :
    (triggered2022 f = some True ∧ regime2024 f ≠ .assessment) ↔
      (exemptCeiling ≤ f.nonSensitive ∧ f.nonSensitive < assessmentFloor) ∨
        (f.nonSensitive < exemptCeiling ∧ heldFloor ≤ f.held) := by
  have h2022 : triggered2022 f = some True ↔
      (exemptCeiling ≤ f.nonSensitive ∨ heldFloor ≤ f.held) := by
    simp [triggered2022, oldLawTriggerNoSensitive, hs, hc, hi, hp]
    exact or_comm
  have h2024 : regime2024 f = .assessment ↔ assessmentFloor ≤ f.nonSensitive := by
    rw [regime2024_assessment_iff]
    unfold triggered2024 article7Trigger
    rw [he, hc, hi, hs]
    simp [sensitiveAssessmentFloor]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h2022] at h1
    have h3 : f.nonSensitive < assessmentFloor := by
      have h4 : ¬ assessmentFloor ≤ f.nonSensitive := by
        intro h
        exact h2 (h2024.mpr h)
      omega
    rcases h1 with hA | hH
    · exact Or.inl ⟨hA, h3⟩
    · by_cases hsmall : f.nonSensitive < exemptCeiling
      · exact Or.inr ⟨hsmall, hH⟩
      · exact Or.inl ⟨by omega, h3⟩
  · rintro (⟨hA, hB⟩ | ⟨hsmall, hH⟩)
    · refine ⟨?_, ?_⟩
      · rw [h2022]; exact Or.inl hA
      · exact fun hcon => not_ge_of_lt hB (h2024.mp hcon)
    · refine ⟨?_, ?_⟩
      · rw [h2022]; exact Or.inr hH
      · intro hcon
        have hle : f.nonSensitive < assessmentFloor := by
          have hstep : exemptCeiling ≤ assessmentFloor := by decide
          omega
        exact not_ge_of_lt hle (h2024.mp hcon)

/-- 旧办法第一项在无重要数据时，若本次未向境外提供个人信息，不凭第二项的身份或规模
或第三项的累计人数触发。 -/
theorem old_rule_without_personal_info_not_triggered (f : Facts)
    (hi : f.importantData = false) (hp : f.providesPersonalInfo = false) :
    triggered2022 f ≠ some True := by
  unfold triggered2022 oldLawTriggerNoSensitive
  by_cases hs : f.sensitive = 0 <;> simp [hs, hi, hp]

/-- 旧法第二项：处理一百万人信息但本次出境的是非个人数据，不凭该项触发。 -/
theorem old_rule_held_only_not_triggered :
    triggered2022 (ordinary 0 0 1000000) = some False := by
  simp [triggered2022, oldLawTriggerNoSensitive, ordinary, heldFloor, exemptCeiling]

/-- 旧法第二项：CIIO 未向境外提供个人信息且无重要数据时，不凭身份触发。 -/
theorem old_rule_ciio_without_personal_export_not_triggered :
    triggered2022 { ordinary 0 0 0 with ciio := true } = some False := by
  simp [triggered2022, oldLawTriggerNoSensitive, ordinary, heldFloor, exemptCeiling]

/-- 旧法第二项：持有百万信息且本次确实提供个人信息时触发；CIIO 提供一人个人信息也触发。 -/
theorem old_rule_personal_export_triggers :
    triggered2022 { ordinary 0 0 1000000 with providesPersonalInfo := true } = some True ∧
      triggered2022 { ordinary 0 0 0 with ciio := true, providesPersonalInfo := true } =
        some True := by
  simp [triggered2022, oldLawTriggerNoSensitive, ordinary, heldFloor, exemptCeiling]

/-- 旧法第一项：重要数据出境在没有提供个人信息时单独触发，与个人信息的第二、三项分开。 -/
theorem old_rule_important_data_without_personal_export :
    triggered2022 { ordinary 0 0 0 with importantData := true } = some True := by
  simp [triggered2022, oldLawTriggerNoSensitive, ordinary, heldFloor, exemptCeiling]

/-- 九十万人：旧法要求评估，新规走标准合同或认证路径。 -/
theorem shift_at_900k :
    triggered2022 (ordinary 900000 0 0) = some True ∧
      regime2024 (ordinary 900000 0 0) = .standardContract := by
  refine ⟨?_, regime_ordinary_contract 900000 0 (by decide) (by decide) (by decide)⟩
  simp [triggered2022, oldLawTriggerNoSensitive, ordinary, heldFloor, exemptCeiling]

/-- 一百万人：两部规范一致要求评估，门槛未位移。 -/
theorem unchanged_at_million :
    triggered2022 (ordinary 1000000 0 0) = some True ∧
      regime2024 (ordinary 1000000 0 0) = .assessment := by
  refine ⟨?_, regime_ordinary_assessment 1000000 0 (by decide)⟩
  simp [triggered2022, oldLawTriggerNoSensitive, ordinary, heldFloor, exemptCeiling]

/-- 持有个人信息已达一百万人、当年出境仅五万人：旧法要求评估，新规免予办理。 -/
theorem held_million_export_small :
    triggered2022 (ordinary 50000 0 1000000) = some True ∧
      regime2024 (ordinary 50000 0 1000000) = .exempt := by
  refine ⟨?_, regime_ordinary_exempt 50000 0 (by decide) (by decide) (by decide)⟩
  simp [triggered2022, oldLawTriggerNoSensitive, ordinary, heldFloor, exemptCeiling]

/-! ## 八、跨年清零的规避窗口 -/

/-- 连续两年各转九十九万九千九百九十九人，合计一百九十九万九千九百九十八人，两年均只需
标准合同或者认证；同一合计人数若发生在单一年度，则须申报评估。 -/
theorem year_reset_window :
    ∃ a b : Nat, a + b = 1999998 ∧
      regime2024 (ordinary a 0 0) = .standardContract ∧
      regime2024 (ordinary b 0 0) = .standardContract ∧
      regime2024 (ordinary (a + b) 0 0) = .assessment := by
  refine ⟨999999, 999999, by decide, boundary_contract_999999, boundary_contract_999999, ?_⟩
  exact regime_ordinary_assessment 1999998 0 (by decide)

/-- 单一年度内门槛单调：已达评估线的人数再增加，分支不会退回标准合同。 -/
theorem single_year_monotone (a b : Nat) (h : a ≤ b)
    (ha : regime2024 (ordinary a 0 0) = .assessment) :
    regime2024 (ordinary b 0 0) = .assessment := by
  rw [regime2024_assessment_iff] at ha ⊢
  unfold triggered2024 article7Trigger at ha ⊢
  simp [ordinary, sensitiveAssessmentFloor, assessmentFloor] at ha ⊢
  omega

/-! ## 九、敏感个人信息的循环豁免 -/

/-- 第五条第四项优先读法：在无优先例外且未触发第七条评估（敏感人数不满一万人）时，
非敏感累计不满十万人即整条免予办理；敏感人数达到一万人已进入评估，不适用该吸收读法。 -/
@[legal_model] def readingAbsorb : LegalModel (Facts → Prop) :=
  ⟨{ source := ⟨⟨.pending "cac_cross_border_flows_2024" "促进和规范数据跨境流动规定",
         "2024-03-22", ArticleId.ordinary 5, "0"⟩,
       "第五条 数据处理者向境外提供个人信息，符合下列条件之一的，免予申报数据出境安全评估、订立个人信息出境标准合同、通过个人信息保护认证：\n（一）为订立、履行个人作为一方当事人的合同，如跨境购物、跨境寄递、跨境汇款、跨境支付、跨境开户、机票酒店预订、签证办理、考试服务等，确需向境外提供个人信息的；\n（二）按照依法制定的劳动规章制度和依法签订的集体合同实施跨境人力资源管理，确需向境外提供员工个人信息的；\n（三）紧急情况下为保护自然人的生命健康和财产安全，确需向境外提供个人信息的；\n（四）关键信息基础设施运营者以外的数据处理者自当年1月1日起累计向境外提供不满10万人个人信息（不含敏感个人信息）的。\n前款所称向境外提供的个人信息，不包括重要数据。"⟩
     methods := [.literal, .systematic]
     conclusion := "先适用第三条、第四条、第五条第一至三项、第六条的例外；无例外且未触发第七条评估时，第五条第四项与第八条均仅适用于关键信息基础设施运营者以外的数据处理者，CIIO 本次未提供个人信息且无重要数据时列为 `.noObligation`，不借用普通处理者的人数豁免。对非 CIIO，第五条第四项的免予办理以本次向境外提供个人信息（providesPersonalInfo = true）及非敏感个人信息不满十万人为前提，按字面不另设敏感个人信息条件；本次未提供个人信息的零人数非个人数据不满足第五条首句，列为 `.noObligation`。"
     scopeNote := "仅保留第五条第四项与第八条优先关系的一种文义读法，不主张其为唯一有权解释；两条路径均保留第八条的主体限制与第五条首句的提供个人信息前提。"
     assumptions := ["不存在第三条、第四条、第五条第一至三项、第六条的优先例外。",
       "第五条第四项与第八条之间没有第三句明文规定优先顺序。"]
     externalFacts := ["是否落入第三至六条优先例外、本次是否向境外提供个人信息、当年累计非敏感与敏感个人信息人数、是否触发评估。"] },
   fun f => regime2024 f = .exempt⟩

/-- 第八条优先读法：敏感个人信息另按一万人线单独判断，非敏感部分清零不吸收敏感部分。 -/
@[legal_model] def readingSeparate : LegalModel (Facts → Prop) :=
  ⟨{ source := ⟨⟨.pending "cac_cross_border_flows_2024" "促进和规范数据跨境流动规定",
         "2024-03-22", ArticleId.ordinary 8, "0"⟩,
       "第八条 关键信息基础设施运营者以外的数据处理者自当年1月1日起累计向境外提供10万人以上、不满100万人个人信息（不含敏感个人信息）或者不满1万人敏感个人信息的，应当依法与境外接收方订立个人信息出境标准合同或者通过个人信息保护认证。\n属于本规定第三条、第四条、第五条、第六条规定情形的，从其规定。"⟩
     methods := [.purposive, .systematic]
     conclusion := "先适用第三条、第四条、第五条第一至三项、第六条的例外；无例外且未触发第七条评估时，第八条仅以关键信息基础设施运营者以外的数据处理者为对象，CIIO 本次未提供个人信息且无重要数据时列为 `.noObligation`，不进入标准合同或者认证。对非 CIIO，第八条对不满一万人敏感个人信息另设标准合同或者认证要求，非敏感部分不满十万人不吸收敏感部分，只要敏感人数大于零且不满一万人，仍须订立标准合同或者通过认证；敏感人数为零时落在第五条第四项分支，仍须核对该条首句的本次提供个人信息前提，未提供则列为 `.noObligation`。"
     scopeNote := "仅保留第五条第四项与第八条优先关系的另一种目的解释读法，不主张其为唯一有权解释；两条路径均保留第八条的主体限制与第五条首句的提供个人信息前提。"
     assumptions := ["不存在第三条、第四条、第五条第一至三项、第六条的优先例外。",
       "第八条的敏感个人信息分支独立于第五条第四项的非敏感人数分支。"]
     externalFacts := ["是否落入第三至六条优先例外、本次是否向境外提供个人信息、当年累计非敏感与敏感个人信息人数、是否触发评估。"] },
   fun f => regime2024Separate f = .exempt⟩

/-- 五千名敏感个人信息、无非敏感出境：字面读法免予办理。 -/
theorem sensitive_exempt_literal : regime2024 (ordinary 0 5000 0) = .exempt :=
  regime_ordinary_exempt 0 5000 (by decide) (by decide) (by decide)

/-- 敏感不足一万人、无非敏感出境：按第八条须订立标准合同。 -/
theorem regime_separate_contract (ns s : Nat) (h0 : 0 < s) (h3 : s < 10000)
    (h2 : ns < 1000000) :
    regime2024Separate (ordinary ns s 0) = .standardContract := by
  have hraw : ¬ article7Trigger (ordinary ns s 0) := by
    unfold article7Trigger
    simp [ordinary, sensitiveAssessmentFloor, assessmentFloor]
    omega
  unfold regime2024Separate
  have hex : ¬ (ordinary ns s 0).exceptionApplies = true := by simp [ordinary]
  have hciio : ¬ (ordinary ns s 0).ciio = true := by simp [ordinary]
  rw [ite_false_of_not hex, ite_false_of_not hraw, ite_false_of_not hciio]
  have hpos : 0 < (ordinary ns s 0).sensitive := h0
  rw [ite_true_of hpos]

/-- 同一事实按第八条单独判断：须订立标准合同或者通过认证。 -/
theorem sensitive_contract_separate :
    regime2024Separate (ordinary 0 5000 0) = .standardContract :=
  regime_separate_contract 0 5000 (by decide) (by decide) (by decide)

/-- 两种读法在同一事实上给出相反结论。 -/
theorem sensitive_readings_disagree :
    DisagreeOn (fun _ => True) readingAbsorb.expected readingSeparate.expected := by
  refine ⟨ordinary 0 5000 0, trivial, Or.inl ⟨?_, ?_⟩⟩
  · exact sensitive_exempt_literal
  · show ¬ (regime2024Separate (ordinary 0 5000 0) = .exempt)
    rw [sensitive_contract_separate]
    simp

/-- 分歧区间内的一组充分条件：非敏感累计不满十万人、本次确有提供个人信息、敏感累计在
一人至九千九百九十九人之间时，两种读法分别给出免予办理与标准合同或认证。本定理只证明
该区间内的结果，不主张对区间外情形给出反向充要刻画。 -/
theorem sensitive_absorption_zone (f : Facts) (hc : f.ciio = false)
    (hi : f.importantData = false) (he : f.exceptionApplies = false)
    (hp : f.providesPersonalInfo = true)
    (hns : f.nonSensitive < exemptCeiling)
    (hpos : 0 < f.sensitive) (hlt : f.sensitive < sensitiveAssessmentFloor) :
    regime2024 f = .exempt ∧ regime2024Separate f = .standardContract := by
  have hraw : ¬ article7Trigger f := by
    unfold article7Trigger
    rw [hc, hi]
    simp only [Bool.false_eq_true, false_and, false_or, true_and]
    rintro (h | h)
    · exact not_ge_of_lt hlt h
    · have hle : f.nonSensitive < assessmentFloor := by
        have hstep : exemptCeiling ≤ assessmentFloor := by decide
        omega
      exact not_ge_of_lt hle h
  have hex : ¬ f.exceptionApplies = true := by simp [he]
  have hciio : ¬ f.ciio = true := by simp [hc]
  constructor
  · unfold regime2024
    rw [ite_false_of_not hex, ite_false_of_not hraw, ite_false_of_not hciio,
      ite_true_of hns, ite_true_of hp]
  · unfold regime2024Separate
    rw [ite_false_of_not hex, ite_false_of_not hraw, ite_false_of_not hciio, ite_true_of hpos]

/-! ## 十、重要数据以“被告知或公开发布”为前提 -/

/-- 处理者自行识别、申报，但未被主管部门告知或者公开发布为重要数据的，不按重要数据申报
评估（条例第三十七条第二句、2024 年规定第二条）。 -/
@[legal_auxiliary "仅陈述合取命题推出其中一项的纯命题逻辑恒等，不单独构成法律判断"]
theorem important_data_requires_notice (selfAssessed notified : Bool) :
    (selfAssessed && notified = true) → notified = true := by
  intro h
  by_cases hn : notified = true
  · exact hn
  · simp [hn] at h

/-- 自评为重要数据但未被告知或公开发布时，普通情形仍按人数门槛判断。 -/
theorem unnotified_important_keeps_exempt :
    regime2024 (ordinary 5000 0 0) = .exempt :=
  regime_ordinary_exempt 5000 0 (by decide) (by decide) (by decide)

end CnLaw.Semantics.DataExport