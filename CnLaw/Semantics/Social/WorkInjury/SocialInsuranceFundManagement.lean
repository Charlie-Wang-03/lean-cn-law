import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Economic.Budget.Compilation

/-!
# 《中华人民共和国社会保险法》社会保险基金管理（第64条—第70条）

《中华人民共和国社会保险法》（2018-12-29 修正，主席令第25号）第64条至第70条。
条文见 `corpus/social_insurance_law.md` 第八章「社会保险基金」。

- 第64条：五类社会保险基金；基本医疗保险基金与生育保险基金合并建账及核算的例外，
  其他各项按险种分别建账、分账核算，执行国家统一会计制度；专款专用，任何组织和个人
  不得侵占或者挪用；基本养老保险基金逐步实行全国统筹，其他基金逐步实行省级统筹。
- 第65条：通过预算实现收支平衡；县级以上人民政府在基金出现支付不足时给予补贴。
- 第66条：按统筹层次设立预算；基本医疗保险基金与生育保险基金预算合并编制的例外，
  其他各项按社会保险项目分别编制。
- 第67条：社会保险基金预算、决算草案的编制、审核和批准依照法律和国务院规定执行。
- 第68条：社会保险基金存入财政专户，具体管理办法由国务院规定。
- 第69条：在保证安全的前提下按国务院规定投资运营实现保值增值；禁止违规投资运营，
  禁止用于平衡其他政府预算、兴建改建办公场所及支付人员经费等，并保留「违反法律、
  行政法规规定挪作其他用途」的兜底禁止。
- 第70条：社会保险经办机构定期向社会公布参保情况及基金收入、支出、结余、收益情况；
  法律未设具体公布周期，不由本模块自设。

第64条建账核算与第66条预算编制使用相互独立的事实变量，不共用一个布尔值。第66条
基本医疗保险基金与生育保险基金合并编制例外通过兼容性适配器与《预算法》既有
`Budget.Compilation.insuranceReview` 衔接：不修改预算法模型，不把两法规则差异误报为
法律冲突。第65条政府向基金补贴（政府→基金）与第69条禁止基金用于平衡其他政府预算
（基金→其他政府预算）资金流向相反，不构成冲突。三态输入均为已核事实，待核不当否定。
-/

namespace CnLaw.Semantics.Social.WorkInjury.SocialInsuranceFundManagement

open CnLaw CnLaw.Organization

/-! ## 第六十四条 社会保险基金分类建账、专款专用与统筹层次 -/

/-- 第64条第1款所列五类社会保险基金；不含第71条的全国社会保障基金。 -/
@[legal_model, legal_non_action] inductive FundKind where
  | pension
  | medical
  | workInjury
  | unemployment
  | maternity
  deriving DecidableEq, Repr

@[legal_model] def fundCatalog : LegalModel (List FundKind) :=
  ⟨{ source := .inEdition ⟨"cn_06_020", "2018-12-29"⟩ 64 "1"
       "社会保险基金包括基本养老保险基金、基本医疗保险基金、工伤保险基金、失业保险基金和生育保险基金。"
     methods := [.literal]
     conclusion := "五类社会保险基金：基本养老保险、基本医疗保险、工伤保险、失业保险、生育保险。"
     scopeNote := "只列五类社会保险基金；全国社会保障基金依第71条单设，不属于本条范围。"
     externalFacts := [] },
   [.pension, .medical, .workInjury, .unemployment, .maternity]⟩

@[legal_model] def fundCatalogTerms : LegalModel.EnumerationMapping fundCatalog where
  entries := [("基本养老保险基金", [.pension]), ("基本医疗保险基金", [.medical]),
    ("工伤保险基金", [.workInjury]), ("失业保险基金", [.unemployment]),
    ("生育保险基金", [.maternity])]

theorem art64_five_funds :
    fundCatalog.expected = [.pension, .medical, .workInjury, .unemployment, .maternity] := rfl

/-- 第64条第1款建账核算：合并范围只含基本医疗保险基金与生育保险基金时为法定例外。 -/
@[legal_model] def accountingRule :
    LegalModel (List FundKind → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_020", "2018-12-29"⟩ 64 "1"
       "除基本医疗保险基金与生育保险基金合并建账及核算外，其他各项社会保险基金按照社会保险险种分别建账，分账核算。"
     methods := [.literal]
     conclusion := "只有基本医疗保险基金与生育保险基金可以合并建账及核算；合并范围含其他险种或未落入例外的，认定未按险种分别建账、分账核算的违反。未合并建账核算时不构成违反。"
     scopeNote := "仅核建账、核算是否违反分别建账分账核算；与第66条预算编制使用独立事实，不共用一个布尔值。"
     externalFacts := ["合并建账及核算所涉基金范围", "是否实际合并建账及核算"] },
   fun funds combined =>
     combined.and (if funds.all (fun f => match f with
       | .medical | .maternity => true
       | _ => false) then .negated else .established)⟩

theorem art64_accounting_exception (c : FactStatus) :
    accountingRule.expected [.medical, .maternity] c = .negated := by
  cases c <;> decide

theorem art64_accounting_non_exception_pair :
    accountingRule.expected [.medical, .pension] .established = .established ∧
    accountingRule.expected [.maternity, .unemployment] .established = .established := by decide

/-- 例外范围不得扩张到工伤等非例外险种：医保与工伤、生育与工伤合并均仍违反。 -/
theorem art64_accounting_work_injury_excluded :
    accountingRule.expected [.medical, .workInjury] .established = .established ∧
    accountingRule.expected [.maternity, .workInjury] .established = .established ∧
    accountingRule.expected [.medical, .maternity, .workInjury] .established = .established := by
  decide

theorem art64_accounting_three_funds :
    accountingRule.expected [.medical, .maternity, .pension] .established = .established ∧
    accountingRule.expected [.medical, .pension, .unemployment] .established = .established := by
  decide

theorem art64_accounting_unknown_exception :
    accountingRule.expected [.medical, .pension] .undetermined = .undetermined := by decide

theorem art64_accounting_not_combined (funds : List FundKind) :
    accountingRule.expected funds .negated = .negated := by
  simp [accountingRule, FactStatus.negated_and]

/-- 第64条第1款第三句：社会保险基金执行国家统一的会计制度。 -/
@[legal_model] def unifiedAccountingSystem : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_020", "2018-12-29"⟩ 64 "1"
       "社会保险基金执行国家统一的会计制度。"
     methods := [.literal]
     conclusion := "社会保险基金须执行国家统一的会计制度；未执行即构成违反，已执行则不构成违反。"
     scopeNote := "只核是否执行国家统一的会计制度，不自行拟定会计制度的具体内容，也不与建账核算规则（accountingRule）混为同一事实。"
     externalFacts := ["是否执行国家统一的会计制度"] },
   fun unified => unified.not⟩

theorem art64_unified_accounting_breach_iff (u : FactStatus) :
    unifiedAccountingSystem.expected u = .established ↔ u = .negated := by
  simp [unifiedAccountingSystem, FactStatus.not_eq_established_iff]

theorem art64_unified_accounting_compliant_iff (u : FactStatus) :
    unifiedAccountingSystem.expected u = .negated ↔ u = .established := by
  simp [unifiedAccountingSystem, FactStatus.not_eq_negated_iff]

theorem art64_unified_accounting_unknown (u : FactStatus) (h : u = .undetermined) :
    unifiedAccountingSystem.expected u = .undetermined := by
  subst h; rfl

/-- 第64条第2款：社会保险基金专款专用，任何组织和个人不得侵占或者挪用。 -/
@[legal_model] def specialPurposeUse :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_020", "2018-12-29"⟩ 64 "2"
       "社会保险基金专款专用，任何组织和个人不得侵占或者挪用。"
     methods := [.literal]
     conclusion := "违反情形为：未专款专用，或者发生侵占、挪用。主体为任何组织和个人，无额外主体限制。"
     scopeNote := "只核专款专用与禁止侵占、挪用；是否构成第69条其他禁止性用途另依该条判断。"
     externalFacts := ["是否专款专用", "是否发生侵占", "是否发生挪用"] },
   fun dedicated embezzled misappropriated =>
     dedicated.not.or (embezzled.or misappropriated)⟩

theorem art64_special_use_violation_iff (d e m : FactStatus) :
    specialPurposeUse.expected d e m = .established ↔
      d = .negated ∨ e = .established ∨ m = .established := by
  simp [specialPurposeUse, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff]

theorem art64_special_use_clean_iff (d e m : FactStatus) :
    specialPurposeUse.expected d e m = .negated ↔
      d = .established ∧ e = .negated ∧ m = .negated := by
  simp [specialPurposeUse, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff]

/-- 第64条第3款：统筹层次目标。基本养老保险基金逐步实行全国统筹，其他基金逐步实行省级统筹。 -/
@[legal_model, legal_non_action] inductive PoolingLevel where
  | national
  | provincial
  deriving DecidableEq, Repr

attribute [legal_auxiliary "基本养老保险基金逐步实行全国统筹的目标层级"] PoolingLevel.national
attribute [legal_auxiliary "其他社会保险基金逐步实行省级统筹的目标层级"] PoolingLevel.provincial

@[legal_model] def poolingTarget : LegalModel (FundKind → PoolingLevel) :=
  ⟨{ source := .inEdition ⟨"cn_06_020", "2018-12-29"⟩ 64 "3"
       "基本养老保险基金逐步实行全国统筹,其他社会保险基金逐步实行省级统筹，具体时间、步骤由国务院规定。"
     methods := [.literal]
     conclusion := "基本养老保险基金的统筹目标层级为全国统筹，其余四类基金为省级统筹；具体时间和步骤由国务院规定。"
     scopeNote := "只列法定目标层级，不判断是否已达到，也不自行设定实施时间表；逐步实行的节奏、时间和步骤以国务院规定为准。"
     externalFacts := ["国务院规定的具体时间、步骤"] },
   fun fund => match fund with
     | .pension => .national
     | _ => .provincial⟩

theorem art64_pooling_pension :
    poolingTarget.expected .pension = .national := rfl

theorem art64_pooling_others (f : FundKind) (h : f ≠ .pension) :
    poolingTarget.expected f = .provincial := by
  cases f <;> first | rfl | exact absurd rfl h

/-! ## 第六十五条 预算收支平衡与政府补贴 -/

/-- 第65条第1款：社会保险基金通过预算实现收支平衡。输出为未通过预算实现收支平衡的违反状态。 -/
@[legal_model] def budgetBalanceRule : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_020", "2018-12-29"⟩ 65 "1"
       "社会保险基金通过预算实现收支平衡。"
     methods := [.literal]
     conclusion := "基金收支平衡须通过预算实现；未通过预算实现收支平衡即违反。"
     scopeNote := "只记录预算平衡是否实现；与实际出现支付不足分列不同事实（第2款另见 subsidyDuty），预算平衡与否不决定补贴义务。"
     externalFacts := ["是否通过预算实现收支平衡"] },
   fun throughBudget => throughBudget.not⟩

/-- 第65条第2款：县级以上人民政府在社会保险基金出现支付不足时给予补贴。
输出为补贴义务状态；不设统一补贴比例或金额。 -/
@[legal_model] def subsidyDuty : LegalModel (Bool → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_020", "2018-12-29"⟩ 65 "2"
       "县级以上人民政府在社会保险基金出现支付不足时，给予补贴。"
     methods := [.literal]
     conclusion := "补贴义务以县级以上人民政府为适格主体、以基金实际出现支付不足为条件；不设统一补贴比例或金额。"
     scopeNote := "是否实际出现支付不足是独立事实，预算平衡（第1款）不等于未出现支付不足。政府向基金补贴的资金方向为政府→基金，与第69条禁止基金→其他政府预算方向相反，不构成冲突。"
     externalFacts := ["是否县级以上人民政府", "基金是否实际出现支付不足"] },
   fun countyOrAbove shortfall =>
     if countyOrAbove then shortfall else .negated⟩

theorem art65_budget_balance_breach_iff (b : FactStatus) :
    budgetBalanceRule.expected b = .established ↔ b = .negated := by
  simp [budgetBalanceRule, FactStatus.not_eq_established_iff]

theorem art65_subsidy_iff (c : Bool) (s : FactStatus) :
    subsidyDuty.expected c s = .established ↔ c = true ∧ s = .established := by
  cases c <;> cases s <;> decide

theorem art65_subsidy_negated_iff (c : Bool) (s : FactStatus) :
    subsidyDuty.expected c s = .negated ↔ c = false ∨ s = .negated := by
  cases c <;> cases s <;> decide

/-- 第65条两款为独立事实与独立输出：预算平衡规则与支付不足补贴义务各有计算，互不代入。 -/
theorem art65_outputs_independent (b : FactStatus) (c : Bool) (s : FactStatus) :
    budgetBalanceRule.expected b = b.not ∧
    subsidyDuty.expected c s = (if c then s else .negated) := by
  exact ⟨rfl, rfl⟩

/-- 预算平衡但出现支付不足时仍产生补贴义务；预算未平衡但无支付不足时不产生。 -/
theorem art65_balance_and_shortfall_cases :
    subsidyDuty.expected true .established = .established ∧
    subsidyDuty.expected true .negated = .negated ∧
    subsidyDuty.expected false .established = .negated ∧
    budgetBalanceRule.expected .established = .negated := by decide

/-! ## 第六十六条 统筹层次预算与合并编制例外（及第67条衔接） -/

/-- 第66条预算编制结果：第一项为未按统筹层次设立预算的违反状态，
第二项为违反分别编制规则的违反状态。 -/
@[legal_model] structure BudgetCompilationResult where
  perLevelViolation : FactStatus
  separateViolation : FactStatus
  deriving DecidableEq, Repr

/-- 第66条第1款：按统筹层次设立预算；除基本医疗保险基金与生育保险基金预算合并编制外，
其他各项按社会保险项目分别编制。这里的事实与第64条建账核算事实相互独立。 -/
@[legal_model] def budgetCompilation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → BudgetCompilationResult) :=
  ⟨{ source := .inEdition ⟨"cn_06_020", "2018-12-29"⟩ 66 "1"
       "社会保险基金按照统筹层次设立预算。除基本医疗保险基金与生育保险基金预算合并编制外，其他社会保险基金预算按照社会保险项目分别编制。"
     methods := [.literal]
     conclusion := "第一句要求按统筹层次设立预算；第二句要求按项目分别编制预算，仅基本医疗保险基金与生育保险基金合并编制为例外。违反分别编制须同时存在项目不同、实际合并编制且不落入例外。"
     scopeNote := "只核预算设立与分别编制；与第64条建账核算分用独立事实变量。合并事实、项目差异或例外是否成立待核时，不认定为确定违反。"
     externalFacts := ["是否按统筹层次设立预算", "合并编制的两项基金是否属不同社会保险项目", "是否属于基本医疗保险基金与生育保险基金合并编制例外", "是否实际合并编制预算"] },
   fun perLevel projectDifferent exceptionApplies combined =>
     { perLevelViolation := perLevel.not
       separateViolation := (projectDifferent.and combined).and exceptionApplies.not }⟩

theorem art66_perLevel_breach_iff (p j e c : FactStatus) :
    (budgetCompilation.expected p j e c).perLevelViolation = .established ↔ p = .negated := by
  simp [budgetCompilation, FactStatus.not_eq_established_iff]

theorem art66_separate_breach_iff (p j e c : FactStatus) :
    (budgetCompilation.expected p j e c).separateViolation = .established ↔
      j = .established ∧ c = .established ∧ e = .negated := by
  simp [budgetCompilation, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, and_assoc]

theorem art66_separate_no_breach_iff (p j e c : FactStatus) :
    (budgetCompilation.expected p j e c).separateViolation = .negated ↔
      j = .negated ∨ c = .negated ∨ e = .established := by
  simp [budgetCompilation, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, or_assoc]

/-- 第66条例外与《预算法》第11条第2款一般规则的兼容性适配器。
基本医疗保险基金与生育保险基金合并编制例外成立时，项目差异维度不判混编，统筹层次维度
仍按一般规则核对；例外不成立或待核时完全沿用预算法既有 `insuranceReview` 输出。 -/
@[legal_model] def insuranceBudgetReview :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_020", "2018-12-29"⟩ 66 "1"
       "社会保险基金按照统筹层次设立预算。除基本医疗保险基金与生育保险基金预算合并编制外，其他社会保险基金预算按照社会保险项目分别编制。"
     supporting := [⟨CnLaw.Semantics.Budget.Compilation.insuranceReview.reading.source,
       .relatedProvision,
       "《预算法》第11条第2款一般规则：按照统筹层次和社会保险项目分别编制，做到收支平衡；社保法第66条对医保与生育保险预算合并编制设特别例外。"⟩]
     methods := [.literal, .systematic]
     conclusion := "例外成立时，仅「项目不同」维度不判混编，统筹层次维度继续按一般规则核对；例外不成立时与预算法 insuranceReview 一般规则一致；例外待核时保留待核，跨层次确定混编仍直接判违反。两法不冲突。"
     scopeNote := "仅通过适配器组合既有预算法模型，不修改预算法模型，不覆盖其输出，也不宣布两法存在矛盾。例外不成立时输出与 insuranceReview 完全一致；例外待核时一般规则初筛不足以确定混编的组合保留待核（跨层次且合编仍确定违反）。"
     externalFacts := ["统筹层次是否不同", "社会保险项目是否不同", "是否不加区分合编预算", "所审预算是否收支平衡", "是否属于医保与生育保险合并编制例外"] },
   fun levelDifferent projectDifferent pooled balanced exceptionApplies =>
     match exceptionApplies with
     | .established =>
       let mixed := levelDifferent.and pooled
       (mixed, mixed.not.and balanced)
     | .undetermined =>
       let mixed := (levelDifferent.or (projectDifferent.and exceptionApplies.not)).and pooled
       (mixed, mixed.not.and balanced)
     | .negated =>
       CnLaw.Semantics.Budget.Compilation.insuranceReview.expected
         levelDifferent projectDifferent pooled balanced⟩

/-- 例外不成立时与预算法一般规则完全一致（不覆盖、不冲突）。 -/
theorem art66_adapter_agrees_with_budget_law (l j p b : FactStatus) :
    insuranceBudgetReview.expected l j p b .negated =
      CnLaw.Semantics.Budget.Compilation.insuranceReview.expected l j p b := by
  simp [insuranceBudgetReview]

/-- 依法合并：医保与生育保险项目不同且预算合并编制，落入例外 → 不判混编；
而无例外的一般规则会判混编，适配器正确给出例外而非宣布冲突。 -/
theorem art66_lawful_merge_exception :
    let facts := insuranceBudgetReview.expected .negated .established .established .established .established
    let general := CnLaw.Semantics.Budget.Compilation.insuranceReview.expected
      .negated .established .established .established
    facts.1 = .negated ∧ facts.2 = .established ∧ general.1 = .established := by
  simp [insuranceBudgetReview, CnLaw.Semantics.Budget.Compilation.insuranceReview]
  decide

/-- 例外成立而统筹层次维度待核：混编与「已平衡且未混编」两项均为待核，不得塌缩为否定。 -/
theorem art66_exception_undetermined_status :
    (insuranceBudgetReview.expected .undetermined .established .established .established
      .established).1 = .undetermined ∧
    (insuranceBudgetReview.expected .undetermined .established .established .established
      .established).2 = .undetermined := by
  simp [insuranceBudgetReview]
  decide

/-- 按统筹层次设立预算：层次事实待核时违反状态保持待核，不得塌缩为否定或成立。 -/
theorem art66_perLevel_unknown_pending (j e c : FactStatus) :
    (budgetCompilation.expected .undetermined j e c).perLevelViolation = .undetermined := by
  simp [budgetCompilation, FactStatus.not]

/-- 例外待核的同层次对照与跨层次确定混编：前者保留待核，后者仍直接成立。 -/
theorem art66_exception_unknown_cases :
    insuranceBudgetReview.expected .negated .established .established .established .undetermined =
      (.undetermined, .undetermined) ∧
    insuranceBudgetReview.expected .established .established .established .established .undetermined =
      (.established, .negated) := by
  simp [insuranceBudgetReview, CnLaw.Semantics.Budget.Compilation.insuranceReview]
  decide

/-- 不同统筹层次：例外仅豁免项目维度，统筹层次不同且合编仍判混编。 -/
theorem art66_exception_keeps_pooling_level_dimension :
    (insuranceBudgetReview.expected .established .established .established .established
      .established).1 = .established := by
  simp [insuranceBudgetReview, CnLaw.Semantics.Budget.Compilation.insuranceReview]
  decide

/-- 预算平衡但存在不当混编：第一项为混编成立，第二项因混编而非「已平衡且未混编」。 -/
theorem art66_balanced_but_improper_pooling :
    (insuranceBudgetReview.expected .negated .established .established .established
      .negated).1 = .established ∧
    (insuranceBudgetReview.expected .negated .established .established .established
      .negated).2 = .negated := by
  simp [insuranceBudgetReview, CnLaw.Semantics.Budget.Compilation.insuranceReview]
  decide

/-- 合法合并但预算尚未平衡：不判混编，第二项亦为否定（预算未平衡）。 -/
theorem art66_lawful_merge_unbalanced :
    (insuranceBudgetReview.expected .negated .established .established .negated
      .established).1 = .negated ∧
    (insuranceBudgetReview.expected .negated .established .established .negated
      .established).2 = .negated := by
  simp [insuranceBudgetReview, CnLaw.Semantics.Budget.Compilation.insuranceReview]
  decide

/-- 合并事实不明：例外待核且项目差异、合编成立时，违反状态待核而非成立。 -/
theorem art66_unknown_exception_pending (p j c : FactStatus) :
    (budgetCompilation.expected p j .undetermined c).separateViolation = .undetermined ↔
      j ≠ .negated ∧ c ≠ .negated := by
  cases p <;> cases j <;> cases c <;> simp [budgetCompilation] <;> decide

/-- 第64条建账核算与第66条预算编制使用独立事实：同一合并事实下两条可分别成立或排除。 -/
theorem art64_art66_independent_facts :
    (accountingRule.expected [.medical, .pension] .established = .established ∧
      (budgetCompilation.expected .established .established .negated .negated).separateViolation =
        .negated) ∧
    (accountingRule.expected [.medical, .pension] .negated = .negated ∧
      (budgetCompilation.expected .established .established .negated .established).separateViolation =
        .established) ∧
    (accountingRule.expected [.medical, .maternity] .established = .negated ∧
      (budgetCompilation.expected .established .established .established .established).separateViolation =
        .negated) := by
  simp [accountingRule, budgetCompilation]
  decide

/-- 第67条：社会保险基金预算、决算草案的编制、审核和批准依照法律和国务院规定执行。 -/
@[legal_model] def budgetDraftProcedure :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_020", "2018-12-29"⟩ 67 "1"
       "社会保险基金预算、决算草案的编制、审核和批准，依照法律和国务院规定执行。"
     methods := [.literal]
     conclusion := "编制、审核、批准三个环节均须依照法律和国务院规定执行，任一环节被否定即整体不满足。"
     scopeNote := "只把第67条作为程序衔接条款，不重复《预算法》一般分层、分项目编制及审批规则；具体程序按法律和国务院规定另核。"
     externalFacts := ["编制是否依照法律和国务院规定", "审核是否依照法律和国务院规定", "批准是否依照法律和国务院规定"] },
   fun drafted reviewed approved => FactStatus.all [drafted, reviewed, approved]⟩

theorem art67_procedure_established_iff (d r a : FactStatus) :
    budgetDraftProcedure.expected d r a = .established ↔
      d = .established ∧ r = .established ∧ a = .established := by
  simp [budgetDraftProcedure, FactStatus.all_eq_established_iff]

theorem art67_procedure_negated_iff (d r a : FactStatus) :
    budgetDraftProcedure.expected d r a = .negated ↔
      .negated = d ∨ .negated = r ∨ .negated = a := by
  simp [budgetDraftProcedure, FactStatus.all_eq_negated_iff]

/-! ## 第六十八条 财政专户存放 -/

/-- 第68条：社会保险基金存入财政专户，具体管理办法由国务院规定。 -/
@[legal_model] def treasuryAccountDeposit : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_020", "2018-12-29"⟩ 68 "1"
       "社会保险基金存入财政专户，具体管理办法由国务院规定。"
     methods := [.literal]
     conclusion := "基金应当存入财政专户；未存入财政专户即违反本条要求。具体管理办法由国务院规定。"
     scopeNote := "只核是否存入财政专户这一法定义务；不自行编造账户计息、拨付等配套管理办法内容，配套规则按国务院规定另核。"
     externalFacts := ["社会保险基金是否存入财政专户"] },
   fun deposited => deposited.not⟩

theorem art68_deposit_breach_iff (d : FactStatus) :
    treasuryAccountDeposit.expected d = .established ↔ d = .negated := by
  simp [treasuryAccountDeposit, FactStatus.not_eq_established_iff]

theorem art68_deposit_compliant_iff (d : FactStatus) :
    treasuryAccountDeposit.expected d = .negated ↔ d = .established := by
  simp [treasuryAccountDeposit, FactStatus.not_eq_negated_iff]

/-! ## 第六十九条 投资运营与禁止性用途 -/

/-- 第65条与第69条的资金流向类型，用于排除两规则冲突的误判。 -/
@[legal_model, legal_non_action] inductive FundFlowDirection where
  | governmentToFund
  | fundToOtherGovernmentBudget
  | fundForOwnExpenditure
  deriving DecidableEq, Repr

attribute [legal_auxiliary "政府向社会保险基金补贴，第65条方向（政府→基金）"] FundFlowDirection.governmentToFund
attribute [legal_auxiliary "基金用于平衡其他政府预算，第69条禁止方向（基金→其他预算）"] FundFlowDirection.fundToOtherGovernmentBudget
attribute [legal_auxiliary "基金用于办公场所建设及人员经费等自身支出，第69条禁止"] FundFlowDirection.fundForOwnExpenditure

/-- 第65条第2款政府向基金补贴的资金方向：政府→基金。 -/
@[legal_model] def subsidyFlowDirection : LegalModel (FundFlowDirection) :=
  ⟨{ source := .inEdition ⟨"cn_06_020", "2018-12-29"⟩ 65 "2"
       "县级以上人民政府在社会保险基金出现支付不足时，给予补贴。"
     methods := [.literal]
     conclusion := "政府向社会保险基金给予补贴的资金方向是政府→基金。"
     scopeNote := "只标识第65条第2款补贴的资金方向，不表示补贴金额或支付动作已完成；与第69条基金→其他政府预算的禁止流向相反。"
     externalFacts := [] },
   .governmentToFund⟩

/-- 第69条第2款禁止的用于平衡其他政府预算的资金方向：基金→其他政府预算。 -/
@[legal_model] def prohibitedBudgetFlow : LegalModel (FundFlowDirection) :=
  ⟨{ source := .inEdition ⟨"cn_06_020", "2018-12-29"⟩ 69 "2"
       "社会保险基金不得违规投资运营，不得用于平衡其他政府预算，不得用于兴建、改建办公场所和支付人员经费、运行费用、管理费用，或者违反法律、行政法规规定挪作其他用途。"
     methods := [.literal]
     conclusion := "第69条第2款禁止将基金用于平衡其他政府预算，资金方向为基金→其他政府预算。"
     scopeNote := "只标识被禁止的资金方向；补贴方向为政府→基金，方向相反，二者并存不构成法律冲突。"
     externalFacts := [] },
   .fundToOtherGovernmentBudget⟩

/-- 第69条事实：第1款安全前提、国务院规定、保值增值；第2款四类禁止情形，
其中最后一类为「违反法律、行政法规规定挪作其他用途」的开放兜底。 -/
@[legal_model] structure InvestmentFacts where
  safetyGuaranteed : FactStatus
  perStateCouncilRules : FactStatus
  valuePreserved : FactStatus
  operatedWithoutAuthorization : FactStatus
  balancedOtherGovernmentBudget : FactStatus
  officeConstructionOrExpenses : FactStatus
  illegalOtherUse : FactStatus
  deriving DecidableEq, Repr

/-- 第69条第1款：在保证安全的前提下，按照国务院规定投资运营实现保值增值；三项合取。 -/
@[legal_model] def lawfulInvestment : LegalModel (InvestmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_020", "2018-12-29"⟩ 69 "1"
       "社会保险基金在保证安全的前提下，按照国务院规定投资运营实现保值增值。"
     methods := [.literal]
     conclusion := "符合第1款的投资运营要求须同时具备保证安全前提、按照国务院规定、实现保值增值三项。"
     scopeNote := "只核第1款正面要求；是否违反第2款禁止性规定另由 prohibitedUse 判断，两者分别输出。"
     externalFacts := ["是否保证安全", "是否按照国务院规定投资运营", "是否实现保值增值"] },
   fun f => f.safetyGuaranteed.and (f.perStateCouncilRules.and f.valuePreserved)⟩

/-- 第69条第2款：禁止性规定；四类并列且最后一项为开放兜底，不作封闭枚举。 -/
@[legal_model] def prohibitedUse : LegalModel (InvestmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_020", "2018-12-29"⟩ 69 "2"
       "社会保险基金不得违规投资运营，不得用于平衡其他政府预算，不得用于兴建、改建办公场所和支付人员经费、运行费用、管理费用，或者违反法律、行政法规规定挪作其他用途。"
     methods := [.literal]
     conclusion := "禁止违规投资运营、用于平衡其他政府预算、用于兴建改建办公场所及支付人员经费等，并保留违反法律、行政法规规定挪作其他用途的兜底；任一成立即违反。"
     scopeNote := "最后一项「违反法律、行政法规规定挪作其他用途」是开放兜底，不把禁止情形封闭为前三类。政府向基金补贴（第65条，政府→基金）与基金用于平衡其他政府预算（第69条禁止，基金→其他预算）方向相反，不构成冲突。"
     externalFacts := ["是否违规投资运营", "是否用于平衡其他政府预算", "是否用于兴建、改建办公场所或支付人员经费、运行费用、管理费用", "是否违反法律、行政法规规定挪作其他用途"] },
   fun f => FactStatus.any [f.operatedWithoutAuthorization, f.balancedOtherGovernmentBudget,
     f.officeConstructionOrExpenses, f.illegalOtherUse]⟩

/-- 第69条两款输出组合：第一项为符合第1款投资运营要求的状态，第二项为违反第2款禁止性规定的状态。 -/
@[legal_auxiliary "第69条两款分别输出的组合辅助"]
def investmentOperation (f : InvestmentFacts) : FactStatus × FactStatus :=
  (lawfulInvestment.expected f, prohibitedUse.expected f)

/-- 锁死第69条两项输出分别为第1款与第2款结果，不得复制、交换或常量化为否定。 -/
theorem art69_investment_operation_eq (f : InvestmentFacts) :
    investmentOperation f = (lawfulInvestment.expected f, prohibitedUse.expected f) := rfl

theorem art69_lawful_investment_iff (f : InvestmentFacts) :
    lawfulInvestment.expected f = .established ↔
      f.safetyGuaranteed = .established ∧ f.perStateCouncilRules = .established ∧
        f.valuePreserved = .established := by
  simp [lawfulInvestment, FactStatus.and_eq_established_iff]

theorem art69_safety_negated_excludes (f : InvestmentFacts)
    (h : f.safetyGuaranteed = .negated) :
    lawfulInvestment.expected f = .negated := by
  simp [lawfulInvestment, h, FactStatus.negated_and]

theorem art69_prohibition_established_iff (f : InvestmentFacts) :
    prohibitedUse.expected f = .established ↔
      f.operatedWithoutAuthorization = .established ∨
      f.balancedOtherGovernmentBudget = .established ∨
      f.officeConstructionOrExpenses = .established ∨
      f.illegalOtherUse = .established := by
  simp only [prohibitedUse]
  rw [FactStatus.any_eq_established_iff]
  simp [List.mem_cons]
  constructor <;> rintro (h | h | h | h) <;> simp_all

theorem art69_prohibition_negated_iff (f : InvestmentFacts) :
    prohibitedUse.expected f = .negated ↔
      f.operatedWithoutAuthorization = .negated ∧
      f.balancedOtherGovernmentBudget = .negated ∧
      f.officeConstructionOrExpenses = .negated ∧
      f.illegalOtherUse = .negated := by
  simp [prohibitedUse, FactStatus.any_eq_negated_iff]

/-- 兜底条款保留：即使前三类列举均被否定，只要「违反法律、行政法规规定挪作其他用途」
成立，违反状态仍为成立（模型未把禁止情形封闭为前三类）。 -/
theorem art69_catchall_preserved :
    prohibitedUse.expected ⟨.established, .established, .established,
      .negated, .negated, .negated, .established⟩ = .established := by
  simp [prohibitedUse]
  decide

theorem art69_catchall_only :
    lawfulInvestment.expected ⟨.established, .established, .established,
      .negated, .negated, .negated, .established⟩ = .established ∧
    prohibitedUse.expected ⟨.established, .established, .established,
      .negated, .negated, .negated, .negated⟩ = .negated := by
  simp [lawfulInvestment, prohibitedUse]
  decide

/-- 第65条补贴与第69条禁止平衡其他政府预算的资金流向相反，规则并存不冲突。 -/
theorem art65_art69_flow_distinct_and_compatible :
    subsidyFlowDirection.expected ≠ prohibitedBudgetFlow.expected ∧
    subsidyDuty.expected true .established = .established ∧
    prohibitedUse.expected ⟨.established, .established, .established,
      .negated, .negated, .negated, .negated⟩ = .negated := by
  refine ⟨by decide, by decide, ?_⟩
  simp [prohibitedUse]
  decide

/-! ## 第七十条 社会保险基金信息披露 -/

/-- 第70条公布项目：参加社会保险情况，以及基金的收入、支出、结余和收益情况。 -/
@[legal_model, legal_non_action] inductive DisclosureItem where
  | participation
  | revenue
  | expenditure
  | surplus
  | returns
  deriving DecidableEq, Repr

@[legal_model] def disclosureCatalog : LegalModel (List DisclosureItem) :=
  ⟨{ source := .inEdition ⟨"cn_06_020", "2018-12-29"⟩ 70 "1"
       "社会保险经办机构应当定期向社会公布参加社会保险情况以及社会保险基金的收入、支出、结余和收益情况。"
     methods := [.literal]
     conclusion := "公布项目为参加社会保险情况，以及基金收入、支出、结余、收益四项，共五项。"
     scopeNote := "只列法定公布项目；法律未规定具体公布周期，「定期」的频率由外部事实与配套规定核定，本模块不自设披露周期。"
     externalFacts := ["各公布项目是否已向社会公布"] },
   [.participation, .revenue, .expenditure, .surplus, .returns]⟩

@[legal_model] def disclosureTerms : LegalModel.EnumerationMapping disclosureCatalog where
  entries := [("参加社会保险情况", [.participation]), ("收入", [.revenue]),
    ("支出", [.expenditure]), ("结余", [.surplus]), ("收益", [.returns])]

/-- 第70条：社会保险经办机构定期向社会公布五项情况；是否经办机构及各项公布情况
分别核定。 -/
@[legal_model] def disclosureCompliance :
    LegalModel (Bool → (DisclosureItem → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_020", "2018-12-29"⟩ 70 "1"
       "社会保险经办机构应当定期向社会公布参加社会保险情况以及社会保险基金的收入、支出、结余和收益情况。"
     methods := [.literal]
     conclusion := "义务主体为社会保险经办机构；公布项目五项须全部公布，任一被否定即不满足。"
     scopeNote := "只核主体是否为经办机构以及五项是否已公布；不自设披露周期、频次或时限。"
     externalFacts := ["是否为社会保险经办机构", "参加社会保险情况以及收入、支出、结余、收益各项是否已向社会公布"] },
   fun isAgency published =>
     if isAgency then FactStatus.all (disclosureCatalog.expected.map published) else .negated⟩

theorem art70_disclosure_established_iff (isAgency : Bool)
    (published : DisclosureItem → FactStatus) :
    disclosureCompliance.expected isAgency published = .established ↔
      isAgency = true ∧ published .participation = .established ∧
        published .revenue = .established ∧ published .expenditure = .established ∧
        published .surplus = .established ∧ published .returns = .established := by
  cases isAgency <;>
    simp [disclosureCompliance, disclosureCatalog, FactStatus.all_eq_established_iff]

theorem art70_non_agency_negated (published : DisclosureItem → FactStatus) :
    disclosureCompliance.expected false published = .negated := by
  simp [disclosureCompliance]

theorem art70_missing_item_negated (published : DisclosureItem → FactStatus)
    (isAgency : Bool) (h : isAgency = true) (item : DisclosureItem)
    (hm : published item = .negated) :
    disclosureCompliance.expected isAgency published = .negated := by
  subst h
  simp only [disclosureCompliance, ↓reduceIte, FactStatus.all_eq_negated_iff, List.mem_map]
  exact ⟨published item, ⟨item, by cases item <;> simp [disclosureCatalog], rfl⟩, hm⟩


/-! ## NormVerify 逐记录原文字符投影（只作原文对照，不替代上述法律模型） -/

@[legal_model, legal_non_action] inductive SocialInsuranceFundNormClause where
  | art64p1
  | art64p2
  | art64p3
  | art65p1
  | art65p2
  | art66p1
  | art67p1
  | art68p1
  | art69p1
  | art69p2
  | art70p1
  deriving DecidableEq, Repr

@[legal_model] def nvArt64p1Model : LegalModel (List SocialInsuranceFundNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_020", "2018-12-29"⟩ (.ordinary 64) "1"
    "社会保险基金包括基本养老保险基金、基本医疗保险基金、工伤保险基金、失业保险基金和生育保险基金。除基本医疗保险基金与生育保险基金合并建账及核算外，其他各项社会保险基金按照社会保险险种分别建账，分账核算。社会保险基金执行国家统一的会计制度。").literalModel
    "第64条第1款原文记录：五类社会保险基金及医保与生育保险合并建账核算例外、其他险种分别建账分账核算、执行国家统一的会计制度。"
    "仅核对第64条第1款原文，规则见 `fundCatalog`、`accountingRule` 与 `unifiedAccountingSystem`。"
    [.art64p1]

@[legal_model] def nvArt64p1Mapping : LegalModel.EnumerationMapping nvArt64p1Model :=
  nvArt64p1Model.mapSingleExplicit
    "社会保险基金包括基本养老保险基金、基本医疗保险基金、工伤保险基金、失业保险基金和生育保险基金。除基本医疗保险基金与生育保险基金合并建账及核算外，其他各项社会保险基金按照社会保险险种分别建账，分账核算。社会保险基金执行国家统一的会计制度"
    [.art64p1]

@[norm_projection] def nvArt64p1Projection : LegalModel.EnumerationProjection nvArt64p1Model :=
  nvArt64p1Mapping.statement .composition
    "社会保险基金"
    (decode := nvArt64p1Mapping.decodeExact
      "包括基本养老保险基金、基本医疗保险基金、工伤保险基金、失业保险基金和生育保险基金；除基本医疗保险基金与生育保险基金合并建账及核算外，其他各项社会保险基金按照社会保险险种分别建账，分账核算；执行国家统一的会计制度"
      "社会保险基金包括基本养老保险基金、基本医疗保险基金、工伤保险基金、失业保险基金和生育保险基金。除基本医疗保险基金与生育保险基金合并建账及核算外，其他各项社会保险基金按照社会保险险种分别建账，分账核算。社会保险基金执行国家统一的会计制度")
    (exceptions := ["基本医疗保险基金与生育保险基金合并建账及核算"])

@[legal_model] def nvArt64p2Model : LegalModel (List SocialInsuranceFundNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_020", "2018-12-29"⟩ (.ordinary 64) "2"
    "社会保险基金专款专用，任何组织和个人不得侵占或者挪用。").literalModel
    "第64条第2款原文记录：社会保险基金专款专用，任何组织和个人不得侵占或者挪用。"
    "仅核对第64条第2款原文，规则见 `specialPurposeUse`。"
    [.art64p2]

@[legal_model] def nvArt64p2Mapping : LegalModel.EnumerationMapping nvArt64p2Model :=
  nvArt64p2Model.mapSingleExplicit
    "社会保险基金专款专用，任何组织和个人不得侵占或者挪用"
    [.art64p2]

@[norm_projection] def nvArt64p2Projection : LegalModel.EnumerationProjection nvArt64p2Model :=
  nvArt64p2Mapping.statement .prohibition
    "任何组织和个人"
    (decode := nvArt64p2Mapping.decodeExact
      "不得侵占或者挪用社会保险基金"
      "社会保险基金专款专用，任何组织和个人不得侵占或者挪用")

@[legal_model] def nvArt64p3Model : LegalModel (List SocialInsuranceFundNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_020", "2018-12-29"⟩ (.ordinary 64) "3"
    "基本养老保险基金逐步实行全国统筹,其他社会保险基金逐步实行省级统筹，具体时间、步骤由国务院规定。").literalModel
    "第64条第3款原文记录：基本养老保险基金逐步全国统筹，其他基金逐步省级统筹，时间步骤由国务院规定。"
    "仅核对第64条第3款原文，规则见 `poolingTarget`。"
    [.art64p3]

@[legal_model] def nvArt64p3Mapping : LegalModel.EnumerationMapping nvArt64p3Model :=
  nvArt64p3Model.mapSingleExplicit
    "基本养老保险基金逐步实行全国统筹,其他社会保险基金逐步实行省级统筹，具体时间、步骤由国务院规定"
    [.art64p3]

@[norm_projection] def nvArt64p3Projection : LegalModel.EnumerationProjection nvArt64p3Model :=
  nvArt64p3Mapping.statement .other
    "基本养老保险基金、其他社会保险基金"
    (decode := nvArt64p3Mapping.decodeExact
      "基本养老保险基金逐步实行全国统筹，其他社会保险基金逐步实行省级统筹，具体时间、步骤由国务院规定"
      "基本养老保险基金逐步实行全国统筹,其他社会保险基金逐步实行省级统筹，具体时间、步骤由国务院规定")
    (proceduralTiming := some "逐步")

@[legal_model] def nvArt65p1Model : LegalModel (List SocialInsuranceFundNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_020", "2018-12-29"⟩ (.ordinary 65) "1"
    "社会保险基金通过预算实现收支平衡。").literalModel
    "第65条第1款原文记录：社会保险基金通过预算实现收支平衡。"
    "仅核对第65条第1款原文，规则见 `budgetBalanceRule`。"
    [.art65p1]

@[legal_model] def nvArt65p1Mapping : LegalModel.EnumerationMapping nvArt65p1Model :=
  nvArt65p1Model.mapSingleExplicit
    "社会保险基金通过预算实现收支平衡"
    [.art65p1]

@[norm_projection] def nvArt65p1Projection : LegalModel.EnumerationProjection nvArt65p1Model :=
  nvArt65p1Mapping.statement .other
    "社会保险基金"
    (decode := nvArt65p1Mapping.decodeExact
      "通过预算实现收支平衡"
      "社会保险基金通过预算实现收支平衡")

@[legal_model] def nvArt65p2Model : LegalModel (List SocialInsuranceFundNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_020", "2018-12-29"⟩ (.ordinary 65) "2"
    "县级以上人民政府在社会保险基金出现支付不足时，给予补贴。").literalModel
    "第65条第2款原文记录：基金出现支付不足时县级以上人民政府给予补贴。"
    "仅核对第65条第2款原文，规则见 `subsidyDuty`。"
    [.art65p2]

@[legal_model] def nvArt65p2Mapping : LegalModel.EnumerationMapping nvArt65p2Model :=
  nvArt65p2Model.mapSingleExplicit
    "县级以上人民政府在社会保险基金出现支付不足时，给予补贴"
    [.art65p2]

@[norm_projection] def nvArt65p2Projection : LegalModel.EnumerationProjection nvArt65p2Model :=
  nvArt65p2Mapping.statement .duty
    "县级以上人民政府"
    (decode := nvArt65p2Mapping.decodeExact
      "给予补贴"
      "县级以上人民政府在社会保险基金出现支付不足时，给予补贴")
    (prerequisites := ["社会保险基金出现支付不足"])

@[legal_model] def nvArt66p1Model : LegalModel (List SocialInsuranceFundNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_020", "2018-12-29"⟩ (.ordinary 66) "1"
    "社会保险基金按照统筹层次设立预算。除基本医疗保险基金与生育保险基金预算合并编制外，其他社会保险基金预算按照社会保险项目分别编制。").literalModel
    "第66条原文记录：按统筹层次设立预算，医保与生育保险预算合并编制为例外，其他基金按社会保险项目分别编制。"
    "仅核对第66条原文，规则见 `budgetCompilation` 与 `insuranceBudgetReview`。"
    [.art66p1]

@[legal_model] def nvArt66p1Mapping : LegalModel.EnumerationMapping nvArt66p1Model :=
  nvArt66p1Model.mapSingleExplicit
    "社会保险基金按照统筹层次设立预算。除基本医疗保险基金与生育保险基金预算合并编制外，其他社会保险基金预算按照社会保险项目分别编制"
    [.art66p1]

@[norm_projection] def nvArt66p1Projection : LegalModel.EnumerationProjection nvArt66p1Model :=
  nvArt66p1Mapping.statement .procedure
    "社会保险基金"
    (decode := nvArt66p1Mapping.decodeExact
      "按照统筹层次设立预算；除基本医疗保险基金与生育保险基金预算合并编制外，其他社会保险基金预算按照社会保险项目分别编制"
      "社会保险基金按照统筹层次设立预算。除基本医疗保险基金与生育保险基金预算合并编制外，其他社会保险基金预算按照社会保险项目分别编制")
    (exceptions := ["基本医疗保险基金与生育保险基金预算合并编制"])

@[legal_model] def nvArt67p1Model : LegalModel (List SocialInsuranceFundNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_020", "2018-12-29"⟩ (.ordinary 67) "1"
    "社会保险基金预算、决算草案的编制、审核和批准，依照法律和国务院规定执行。").literalModel
    "第67条原文记录：基金预算、决算草案的编制、审核和批准依照法律和国务院规定执行。"
    "仅核对第67条原文，规则见 `budgetDraftProcedure`。"
    [.art67p1]

@[legal_model] def nvArt67p1Mapping : LegalModel.EnumerationMapping nvArt67p1Model :=
  nvArt67p1Model.mapSingleExplicit
    "社会保险基金预算、决算草案的编制、审核和批准，依照法律和国务院规定执行"
    [.art67p1]

@[norm_projection] def nvArt67p1Projection : LegalModel.EnumerationProjection nvArt67p1Model :=
  nvArt67p1Mapping.statement .procedure
    "社会保险基金预算、决算草案的编制、审核和批准"
    (decode := nvArt67p1Mapping.decodeExact
      "依照法律和国务院规定执行"
      "社会保险基金预算、决算草案的编制、审核和批准，依照法律和国务院规定执行")

@[legal_model] def nvArt68p1Model : LegalModel (List SocialInsuranceFundNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_020", "2018-12-29"⟩ (.ordinary 68) "1"
    "社会保险基金存入财政专户，具体管理办法由国务院规定。").literalModel
    "第68条原文记录：社会保险基金存入财政专户，具体管理办法由国务院规定。"
    "仅核对第68条原文，规则见 `treasuryAccountDeposit`。"
    [.art68p1]

@[legal_model] def nvArt68p1Mapping : LegalModel.EnumerationMapping nvArt68p1Model :=
  nvArt68p1Model.mapSingleExplicit
    "社会保险基金存入财政专户，具体管理办法由国务院规定"
    [.art68p1]

@[norm_projection] def nvArt68p1Projection : LegalModel.EnumerationProjection nvArt68p1Model :=
  nvArt68p1Mapping.statement .other
    "社会保险基金"
    (decode := nvArt68p1Mapping.decodeExact
      "存入财政专户，具体管理办法由国务院规定"
      "社会保险基金存入财政专户，具体管理办法由国务院规定")

@[legal_model] def nvArt69p1Model : LegalModel (List SocialInsuranceFundNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_020", "2018-12-29"⟩ (.ordinary 69) "1"
    "社会保险基金在保证安全的前提下，按照国务院规定投资运营实现保值增值。").literalModel
    "第69条第1款原文记录：在保证安全的前提下按照国务院规定投资运营实现保值增值。"
    "仅核对第69条第1款原文，规则见 `lawfulInvestment`。"
    [.art69p1]

@[legal_model] def nvArt69p1Mapping : LegalModel.EnumerationMapping nvArt69p1Model :=
  nvArt69p1Model.mapSingleExplicit
    "社会保险基金在保证安全的前提下，按照国务院规定投资运营实现保值增值"
    [.art69p1]

@[norm_projection] def nvArt69p1Projection : LegalModel.EnumerationProjection nvArt69p1Model :=
  nvArt69p1Mapping.statement .permission
    "社会保险基金"
    (decode := nvArt69p1Mapping.decodeExact
      "按照国务院规定投资运营实现保值增值"
      "社会保险基金在保证安全的前提下，按照国务院规定投资运营实现保值增值")
    (prerequisites := ["保证安全"])

@[legal_model] def nvArt69p2Model : LegalModel (List SocialInsuranceFundNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_020", "2018-12-29"⟩ (.ordinary 69) "2"
    "社会保险基金不得违规投资运营，不得用于平衡其他政府预算，不得用于兴建、改建办公场所和支付人员经费、运行费用、管理费用，或者违反法律、行政法规规定挪作其他用途。").literalModel
    "第69条第2款原文记录：禁止违规投资运营、平衡其他政府预算、兴建改建办公场所及支付人员经费等，并保留违法挪作其他用途兜底。"
    "仅核对第69条第2款原文，规则见 `prohibitedUse`。"
    [.art69p2]

@[legal_model] def nvArt69p2Mapping : LegalModel.EnumerationMapping nvArt69p2Model :=
  nvArt69p2Model.mapSingleExplicit
    "社会保险基金不得违规投资运营，不得用于平衡其他政府预算，不得用于兴建、改建办公场所和支付人员经费、运行费用、管理费用，或者违反法律、行政法规规定挪作其他用途"
    [.art69p2]

@[norm_projection] def nvArt69p2Projection : LegalModel.EnumerationProjection nvArt69p2Model :=
  nvArt69p2Mapping.statement .prohibition
    "社会保险基金"
    (decode := nvArt69p2Mapping.decodeExact
      "不得违规投资运营，不得用于平衡其他政府预算，不得用于兴建、改建办公场所和支付人员经费、运行费用、管理费用，或者违反法律、行政法规规定挪作其他用途"
      "社会保险基金不得违规投资运营，不得用于平衡其他政府预算，不得用于兴建、改建办公场所和支付人员经费、运行费用、管理费用，或者违反法律、行政法规规定挪作其他用途")

@[legal_model] def nvArt70p1Model : LegalModel (List SocialInsuranceFundNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_020", "2018-12-29"⟩ (.ordinary 70) "1"
    "社会保险经办机构应当定期向社会公布参加社会保险情况以及社会保险基金的收入、支出、结余和收益情况。").literalModel
    "第70条原文记录：社会保险经办机构定期向社会公布参保情况及基金收入、支出、结余、收益情况。"
    "仅核对第70条原文，规则见 `disclosureCatalog` 与 `disclosureCompliance`。"
    [.art70p1]

@[legal_model] def nvArt70p1Mapping : LegalModel.EnumerationMapping nvArt70p1Model :=
  nvArt70p1Model.mapSingleExplicit
    "社会保险经办机构应当定期向社会公布参加社会保险情况以及社会保险基金的收入、支出、结余和收益情况"
    [.art70p1]

@[norm_projection] def nvArt70p1Projection : LegalModel.EnumerationProjection nvArt70p1Model :=
  nvArt70p1Mapping.statement .duty
    "社会保险经办机构"
    (decode := nvArt70p1Mapping.decodeExact
      "定期向社会公布参加社会保险情况以及社会保险基金的收入、支出、结余和收益情况"
      "社会保险经办机构应当定期向社会公布参加社会保险情况以及社会保险基金的收入、支出、结余和收益情况")
    (proceduralTiming := some "定期")


-- 锁定各模型的条、款与施行版本，防止条号或款次被误改（同时用于捕获条号变异）。
example :
    fundCatalog.provision = ⟨.registered "cn_06_020", "2018-12-29", .ordinary 64, "1"⟩ ∧
    accountingRule.provision = ⟨.registered "cn_06_020", "2018-12-29", .ordinary 64, "1"⟩ ∧
    unifiedAccountingSystem.provision = ⟨.registered "cn_06_020", "2018-12-29", .ordinary 64, "1"⟩ ∧
    specialPurposeUse.provision = ⟨.registered "cn_06_020", "2018-12-29", .ordinary 64, "2"⟩ ∧
    poolingTarget.provision = ⟨.registered "cn_06_020", "2018-12-29", .ordinary 64, "3"⟩ ∧
    budgetBalanceRule.provision = ⟨.registered "cn_06_020", "2018-12-29", .ordinary 65, "1"⟩ ∧
    subsidyDuty.provision = ⟨.registered "cn_06_020", "2018-12-29", .ordinary 65, "2"⟩ ∧
    subsidyFlowDirection.provision = ⟨.registered "cn_06_020", "2018-12-29", .ordinary 65, "2"⟩ ∧
    budgetCompilation.provision = ⟨.registered "cn_06_020", "2018-12-29", .ordinary 66, "1"⟩ ∧
    insuranceBudgetReview.provision = ⟨.registered "cn_06_020", "2018-12-29", .ordinary 66, "1"⟩ ∧
    budgetDraftProcedure.provision = ⟨.registered "cn_06_020", "2018-12-29", .ordinary 67, "1"⟩ ∧
    treasuryAccountDeposit.provision = ⟨.registered "cn_06_020", "2018-12-29", .ordinary 68, "1"⟩ ∧
    lawfulInvestment.provision = ⟨.registered "cn_06_020", "2018-12-29", .ordinary 69, "1"⟩ ∧
    prohibitedUse.provision = ⟨.registered "cn_06_020", "2018-12-29", .ordinary 69, "2"⟩ ∧
    prohibitedBudgetFlow.provision = ⟨.registered "cn_06_020", "2018-12-29", .ordinary 69, "2"⟩ ∧
    disclosureCatalog.provision = ⟨.registered "cn_06_020", "2018-12-29", .ordinary 70, "1"⟩ ∧
    disclosureCompliance.provision = ⟨.registered "cn_06_020", "2018-12-29", .ordinary 70, "1"⟩ ∧
    nvArt64p1Model.provision = ⟨.registered "cn_06_020", "2018-12-29", .ordinary 64, "1"⟩ ∧
    nvArt64p2Model.provision = ⟨.registered "cn_06_020", "2018-12-29", .ordinary 64, "2"⟩ ∧
    nvArt64p3Model.provision = ⟨.registered "cn_06_020", "2018-12-29", .ordinary 64, "3"⟩ ∧
    nvArt65p1Model.provision = ⟨.registered "cn_06_020", "2018-12-29", .ordinary 65, "1"⟩ ∧
    nvArt65p2Model.provision = ⟨.registered "cn_06_020", "2018-12-29", .ordinary 65, "2"⟩ ∧
    nvArt66p1Model.provision = ⟨.registered "cn_06_020", "2018-12-29", .ordinary 66, "1"⟩ ∧
    nvArt67p1Model.provision = ⟨.registered "cn_06_020", "2018-12-29", .ordinary 67, "1"⟩ ∧
    nvArt68p1Model.provision = ⟨.registered "cn_06_020", "2018-12-29", .ordinary 68, "1"⟩ ∧
    nvArt69p1Model.provision = ⟨.registered "cn_06_020", "2018-12-29", .ordinary 69, "1"⟩ ∧
    nvArt69p2Model.provision = ⟨.registered "cn_06_020", "2018-12-29", .ordinary 69, "2"⟩ ∧
    nvArt70p1Model.provision = ⟨.registered "cn_06_020", "2018-12-29", .ordinary 70, "1"⟩ := by
  decide

end CnLaw.Semantics.Social.WorkInjury.SocialInsuranceFundManagement