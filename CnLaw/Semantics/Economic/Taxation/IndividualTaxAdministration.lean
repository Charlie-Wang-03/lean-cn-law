import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Economic.Taxation.IndividualFiling

/-!
《中华人民共和国个人所得税法》（1980-09-10 通过，2018-08-31 第七次修正，2019-01-01 起施行）
第9条、第14条、第15条专题模型。

- 第9条：所得人为纳税人，支付所得的单位或者个人为扣缴义务人；有中国公民身份号码的
  以该号码为纳税人识别号，没有的由税务机关赋号；扣缴时纳税人向扣缴义务人提供识别号。
- 第14条：已预扣、代扣的税款在次月十五日内缴入国库并报送扣缴申报表，缴库与报送
  分别判断；汇算清缴退税经税务机关审核后按国库管理规定办理。
- 第15条：有关主管部门协助确认身份、金融账户信息并提供专项附加扣除信息；税务机关
  核验、登记机构查验；信用信息纳入与联合激励惩戒。本条未规定未查验即交易无效，
  也未把信息缺失当成偷税成立。

次月十五日的基准日算法与既有 `IndividualFiling.withoutAgent` 相同并已证等价；是否
因配套规则调整实际期限以独立输入承载，不由本模块臆造。第13条第1款（无扣缴义务人）
与第13条第2款（有扣缴义务人未扣缴）由既有 `IndividualFiling` 模型处理，本模块仅就
第14条已预扣、代扣后的状态作区分，不重设第13条期限。三态输入均为已核事实，待核
状态不当作否定。
-/

namespace CnLaw.Semantics.Economic.Taxation.IndividualTaxAdministration

open CnLaw CnLaw.Organization CnLaw.TimePeriod

/-! ## 第九条 纳税人、扣缴义务人与纳税人识别号 -/

/-- 第9条第1款：第一项为所得人的纳税人身份，第二项为支付人的扣缴义务人身份。 -/
@[legal_model] def roleAssignment : LegalModel (Bool → Bool → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_002", "2019-01-01"⟩ 9 "1"
       "个人所得税以所得人为纳税人，以支付所得的单位或者个人为扣缴义务人。"
     methods := [.literal]
     conclusion := "取得所得的人为纳税人；支付所得的单位或者个人为扣缴义务人，单位与个人均可成为扣缴义务人。"
     scopeNote := "只分配纳税人、扣缴义务人两个身份，不判断所得是否应税、是否已实际取得或是否已扣缴。"
     externalFacts := ["是否为取得所得的所得人", "是否为支付所得的单位或者个人"] },
   fun earnsIncome paysIncome =>
     (FactStatus.ofBool earnsIncome, FactStatus.ofBool paysIncome)⟩

theorem art9_taxpayer_iff (e p : Bool) :
    (roleAssignment.expected e p).1 = .established ↔ e = true := by
  cases e <;> cases p <;> decide

theorem art9_taxpayer_negated_iff (e p : Bool) :
    (roleAssignment.expected e p).1 = .negated ↔ e = false := by
  cases e <;> cases p <;> decide

theorem art9_agent_iff (e p : Bool) :
    (roleAssignment.expected e p).2 = .established ↔ p = true := by
  cases e <;> cases p <;> decide

theorem art9_agent_negated_iff (e p : Bool) :
    (roleAssignment.expected e p).2 = .negated ↔ p = false := by
  cases e <;> cases p <;> decide

/-- 纳税人识别号的确定来源。 -/
@[legal_model, legal_non_action] inductive TaxpayerIdSource where
  | citizenIdNumber
  | authorityAssigned
  | pending
  deriving DecidableEq, Repr

attribute [legal_auxiliary "以中国公民身份号码为纳税人识别号"] TaxpayerIdSource.citizenIdNumber
attribute [legal_auxiliary "没有中国公民身份号码时由税务机关赋予纳税人识别号"] TaxpayerIdSource.authorityAssigned
attribute [legal_auxiliary "身份号码情况待核，不预先选定来源"] TaxpayerIdSource.pending

/-- 第9条第2款第一、二句：有中国公民身份号码的以该号码为纳税人识别号，没有的由税务机关赋予。 -/
@[legal_model] def taxpayerIdDesignation : LegalModel (FactStatus → TaxpayerIdSource) :=
  ⟨{ source := .inEdition ⟨"cn_05_002", "2019-01-01"⟩ 9 "2"
       "纳税人有中国公民身份号码的，以中国公民身份号码为纳税人识别号；纳税人没有中国公民身份号码的，由税务机关赋予其纳税人识别号。"
     methods := [.literal]
     conclusion := "是否持有中国公民身份号码决定识别号来源：有的用该号码，没有的由税务机关赋号。"
     scopeNote := "只确定识别号来源，不涉及号码具体取值或赋号程序。身份号码情况待核时不预先选择来源。"
     externalFacts := ["纳税人是否持有中国公民身份号码"] },
   fun hasCitizenId => match hasCitizenId with
     | .established => .citizenIdNumber
     | .negated => .authorityAssigned
     | .undetermined => .pending⟩

theorem art9_id_designation_iff (s : FactStatus) :
    taxpayerIdDesignation.expected s = .citizenIdNumber ↔ s = .established := by
  cases s <;> decide

theorem art9_id_authority_iff (s : FactStatus) :
    taxpayerIdDesignation.expected s = .authorityAssigned ↔ s = .negated := by
  cases s <;> decide

theorem art9_id_pending_iff (s : FactStatus) :
    taxpayerIdDesignation.expected s = .pending ↔ s = .undetermined := by
  cases s <;> decide

/-- 第9条第2款第三句：扣缴义务人扣缴税款时，纳税人应当向扣缴义务人提供纳税人识别号。 -/
@[legal_model] def idProvisionDuty : LegalModel (Bool → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_002", "2019-01-01"⟩ 9 "2"
       "扣缴义务人扣缴税款时，纳税人应当向扣缴义务人提供纳税人识别号。"
     methods := [.literal]
     conclusion := "提供识别号的义务以纳税人身份且发生扣缴为条件；未发生扣缴时不触发。"
     scopeNote := "只判断提供识别号义务是否成立；不判断识别号来源（另见 taxpayerIdDesignation），也不判断是否实际提供。"
     externalFacts := ["是否为纳税人", "扣缴义务人是否已扣缴税款"] },
   fun isTaxpayer withholds => if isTaxpayer then withholds else .negated⟩

theorem art9_provision_duty_iff (t : Bool) (w : FactStatus) :
    idProvisionDuty.expected t w = .established ↔ t = true ∧ w = .established := by
  cases t <;> cases w <;> decide

theorem art9_provision_no_duty_iff (t : Bool) (w : FactStatus) :
    idProvisionDuty.expected t w = .negated ↔ t = false ∨ w = .negated := by
  cases t <;> cases w <;> decide

/-! ## 第十四条 扣缴缴库、报送与汇算清缴退税 -/

/-- 第14条第1款法定基准期限：预扣、代扣所属月份的次月十五日。 -/
@[legal_model] def statutoryRemittanceDeadline : LegalModel (Ymd → Option Ymd) :=
  ⟨{ source := .inEdition ⟨"cn_05_002", "2019-01-01"⟩ 14 "1"
       "扣缴义务人每月或者每次预扣、代扣的税款，应当在次月十五日内缴入国库，并向税务机关报送扣缴个人所得税申报表。"
     methods := [.literal]
     conclusion := "以预扣、代扣所属月份的次月十五日为基准日，十二月对应次年一月十五日。"
     scopeNote := "只算法定基准日；非法日期返回空值。不把公历月份折成固定天数，也不臆造法定休息日顺延；配套规则对实际期限的调整另由 independent 参数承载。"
     externalFacts := ["预扣、代扣税款所属月份"] },
   fun d => if d.valid then
     some (if d.month = 12 then ⟨d.year + 1, 1, 15⟩ else ⟨d.year, d.month + 1, 15⟩)
   else none⟩

/-- 第14条第1款实际期限：有经核实的配套规则调整期限时以调整后日期为准，否则按法定基准日。 -/
@[legal_model] def actualRemittanceDeadline : LegalModel (Ymd → Option Ymd → Option Ymd) :=
  ⟨{ source := .inEdition ⟨"cn_05_002", "2019-01-01"⟩ 14 "1"
       "扣缴义务人每月或者每次预扣、代扣的税款，应当在次月十五日内缴入国库，并向税务机关报送扣缴个人所得税申报表。"
     methods := [.literal]
     conclusion := "未提供调整期限时按次月十五日基准日；提供经核实的调整期限时按调整后日期，两者分开登记。"
     scopeNote := "调整期限只能由外部已核事实提供，模型不自行生成节假日顺延或延期规则；调整日期非法返回空值。"
     externalFacts := ["所属月份", "配套规则调整后的实际期限（如有）"] },
   fun d adjusted => match adjusted with
     | some a => if a.valid then some a else none
     | none => statutoryRemittanceDeadline.expected d⟩

theorem art14_deadline_rollover (d : Ymd) (h : d.valid) (hd : d.month = 12) :
    statutoryRemittanceDeadline.expected d = some ⟨d.year + 1, 1, 15⟩ := by
  simp [statutoryRemittanceDeadline, h, hd]

theorem art14_deadline_same_year (d : Ymd) (h : d.valid) (hd : d.month < 12) :
    statutoryRemittanceDeadline.expected d = some ⟨d.year, d.month + 1, 15⟩ := by
  simp [statutoryRemittanceDeadline, h, Nat.ne_of_lt hd]

theorem art14_deadline_invalid (d : Ymd) (h : d.valid = false) :
    statutoryRemittanceDeadline.expected d = none := by
  simp [statutoryRemittanceDeadline, h]

/-- 与既有第13条第1款基准日算法同构：同为次月十五日，证明复用同一时间内核。 -/
theorem art14_deadline_eq_filing_base (d : Ymd) :
    statutoryRemittanceDeadline.expected d =
      CnLaw.Semantics.Economic.Taxation.IndividualFiling.withoutAgent.expected d := by
  simp [statutoryRemittanceDeadline, CnLaw.Semantics.Economic.Taxation.IndividualFiling.withoutAgent]

theorem art14_actual_no_adjustment (d : Ymd) :
    actualRemittanceDeadline.expected d none = statutoryRemittanceDeadline.expected d := rfl

theorem art14_actual_with_adjustment (d a : Ymd) (h : a.valid) :
    actualRemittanceDeadline.expected d (some a) = some a := by
  simp [actualRemittanceDeadline, h]

theorem art14_actual_invalid_adjustment (d a : Ymd) (h : a.valid = false) :
    actualRemittanceDeadline.expected d (some a) = none := by
  simp [actualRemittanceDeadline, h]

/-- 次月十五日基准日与第13条第2款的次年六月三十日属于不同条款与不同前提，不得混用。 -/
theorem art14_deadline_distinct_from_missed_payment :
    statutoryRemittanceDeadline.expected ⟨2025, 1, 10⟩ = some ⟨2025, 2, 15⟩ ∧
    CnLaw.Semantics.Economic.Taxation.IndividualFiling.missedPayment.expected
      ⟨2025, 1, 10⟩ (some none) = some ⟨2026, 6, 30⟩ := by decide

/-- 单项义务的履行状态：未触发、已履行、确定未履行、待核。 -/
@[legal_model, legal_non_action] inductive DutyStatus where
  | notTriggered
  | performed
  | breached
  | pending
  deriving DecidableEq, Repr

attribute [legal_auxiliary "义务触发事实被否定，义务未发生"] DutyStatus.notTriggered
attribute [legal_auxiliary "义务已发生且履行事实成立"] DutyStatus.performed
attribute [legal_auxiliary "义务已发生且履行事实被否定"] DutyStatus.breached
attribute [legal_auxiliary "触发或履行事实之一待核"] DutyStatus.pending

/-- 根据义务触发与履行事实得到单项义务状态（强克莱尼口径：待核不当否定）。 -/
@[legal_auxiliary "第14条缴库、报送及第15条信用措施共用的单项义务状态计算"]
def dutyStatusOf : FactStatus → FactStatus → DutyStatus
  | .negated, _ => .notTriggered
  | .undetermined, _ => .pending
  | .established, .established => .performed
  | .established, .negated => .breached
  | .established, .undetermined => .pending

/-- 第14条第1款的事实：是否已预扣、代扣，是否已缴库，是否已报送申报表。 -/
@[legal_model] structure RemittanceFacts where
  withholdingOccurred : FactStatus
  remittedToTreasury : FactStatus
  returnSubmitted : FactStatus
  deriving DecidableEq, Repr

/-- 第14条第1款两项义务分别输出：第一项为缴库义务状态，第二项为报送申报表义务状态。 -/
@[legal_model] def remittanceAndFiling :
    LegalModel (RemittanceFacts → DutyStatus × DutyStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_002", "2019-01-01"⟩ 14 "1"
       "扣缴义务人每月或者每次预扣、代扣的税款，应当在次月十五日内缴入国库，并向税务机关报送扣缴个人所得税申报表。"
     methods := [.literal]
     conclusion := "已预扣、代扣税款后，缴入国库与报送扣缴申报表是两项并列义务，各自独立判断履行状态。"
     scopeNote := "两项义务均由预扣、代扣事实触发；缴库不代替报送，报送不代替缴库。本款不含汇算清缴退税。模型只读履行事实，不判断当前是否逾期。"
     externalFacts := ["是否已预扣、代扣税款", "是否已缴入国库", "是否已报送扣缴个人所得税申报表"] },
   fun f =>
     (dutyStatusOf f.withholdingOccurred f.remittedToTreasury,
      dutyStatusOf f.withholdingOccurred f.returnSubmitted)⟩

theorem dutyStatusOf_breached_iff (t d : FactStatus) :
    dutyStatusOf t d = .breached ↔ t = .established ∧ d = .negated := by
  cases t <;> cases d <;> decide

theorem dutyStatusOf_performed_iff (t d : FactStatus) :
    dutyStatusOf t d = .performed ↔ t = .established ∧ d = .established := by
  cases t <;> cases d <;> decide

theorem dutyStatusOf_notTriggered_iff (t d : FactStatus) :
    dutyStatusOf t d = .notTriggered ↔ t = .negated := by
  cases t <;> cases d <;> decide

theorem dutyStatusOf_pending_iff (t d : FactStatus) :
    dutyStatusOf t d = .pending ↔ t = .undetermined ∨ (t = .established ∧ d = .undetermined) := by
  cases t <;> cases d <;> decide

theorem art14_remittance_breach_iff (f : RemittanceFacts) :
    (remittanceAndFiling.expected f).1 = .breached ↔
      f.withholdingOccurred = .established ∧ f.remittedToTreasury = .negated := by
  exact dutyStatusOf_breached_iff f.withholdingOccurred f.remittedToTreasury

theorem art14_filing_breach_iff (f : RemittanceFacts) :
    (remittanceAndFiling.expected f).2 = .breached ↔
      f.withholdingOccurred = .established ∧ f.returnSubmitted = .negated := by
  exact dutyStatusOf_breached_iff f.withholdingOccurred f.returnSubmitted

theorem art14_filing_performed_iff (f : RemittanceFacts) :
    (remittanceAndFiling.expected f).2 = .performed ↔
      f.withholdingOccurred = .established ∧ f.returnSubmitted = .established := by
  exact dutyStatusOf_performed_iff f.withholdingOccurred f.returnSubmitted

theorem art14_filing_notTriggered_iff (f : RemittanceFacts) :
    (remittanceAndFiling.expected f).2 = .notTriggered ↔ f.withholdingOccurred = .negated := by
  exact dutyStatusOf_notTriggered_iff f.withholdingOccurred f.returnSubmitted

theorem art14_filing_pending_iff (f : RemittanceFacts) :
    (remittanceAndFiling.expected f).2 = .pending ↔
      f.withholdingOccurred = .undetermined ∨
        (f.withholdingOccurred = .established ∧ f.returnSubmitted = .undetermined) := by
  exact dutyStatusOf_pending_iff f.withholdingOccurred f.returnSubmitted

theorem art14_remittance_performed_iff (f : RemittanceFacts) :
    (remittanceAndFiling.expected f).1 = .performed ↔
      f.withholdingOccurred = .established ∧ f.remittedToTreasury = .established := by
  exact dutyStatusOf_performed_iff f.withholdingOccurred f.remittedToTreasury

theorem art14_remittance_notTriggered_iff (f : RemittanceFacts) :
    (remittanceAndFiling.expected f).1 = .notTriggered ↔ f.withholdingOccurred = .negated := by
  exact dutyStatusOf_notTriggered_iff f.withholdingOccurred f.remittedToTreasury

theorem art14_remittance_pending_iff (f : RemittanceFacts) :
    (remittanceAndFiling.expected f).1 = .pending ↔
      f.withholdingOccurred = .undetermined ∨
        (f.withholdingOccurred = .established ∧ f.remittedToTreasury = .undetermined) := by
  exact dutyStatusOf_pending_iff f.withholdingOccurred f.remittedToTreasury

theorem art14_components_independent :
    (remittanceAndFiling.expected ⟨.established, .established, .negated⟩).1 = .performed ∧
    (remittanceAndFiling.expected ⟨.established, .established, .negated⟩).2 = .breached ∧
    (remittanceAndFiling.expected ⟨.established, .negated, .established⟩).1 = .breached ∧
    (remittanceAndFiling.expected ⟨.established, .negated, .established⟩).2 = .performed := by
  decide

/-- 第14条相关的七类状态，互不合并。 -/
@[legal_model, legal_non_action] inductive WithholdingState where
  | noAgent
  | agentFailedToWithhold
  | withheldNotRemitted
  | remittedNotFiled
  | filedNotRemitted
  | fullyPerformed
  | factsPending
  deriving DecidableEq, Repr

attribute [legal_auxiliary "根本没有扣缴义务人，对应第13条第1款自行申报情形"] WithholdingState.noAgent
attribute [legal_auxiliary "存在扣缴义务人但未扣缴，对应第13条第2款情形"] WithholdingState.agentFailedToWithhold
attribute [legal_auxiliary "已经扣缴但尚未缴库且未报送申报表"] WithholdingState.withheldNotRemitted
attribute [legal_auxiliary "已经缴库但尚未报送申报表"] WithholdingState.remittedNotFiled
attribute [legal_auxiliary "已经报送申报表但尚未缴库"] WithholdingState.filedNotRemitted
attribute [legal_auxiliary "已扣缴、已缴库且已报送，全部义务履行完毕"] WithholdingState.fullyPerformed
attribute [legal_auxiliary "关键事实待核，不归入任何确定状态"] WithholdingState.factsPending

/-- 依四项事实归入七类状态之一；事实组合按有无扣缴义务人先行分流。 -/
@[legal_auxiliary "七类未履行状态的归并计算"]
def withholdingStateOf : FactStatus → FactStatus → FactStatus → FactStatus → WithholdingState
  | .negated, _, _, _ => .noAgent
  | .undetermined, _, _, _ => .factsPending
  | .established, .negated, _, _ => .agentFailedToWithhold
  | .established, .undetermined, _, _ => .factsPending
  | .established, .established, .established, .established => .fullyPerformed
  | .established, .established, .established, .negated => .remittedNotFiled
  | .established, .established, .negated, .established => .filedNotRemitted
  | .established, .established, .negated, .negated => .withheldNotRemitted
  | .established, .established, .negated, .undetermined => .factsPending
  | .established, .established, .established, .undetermined => .factsPending
  | .established, .established, .undetermined, _ => .factsPending

/-- 扣缴义务履行状态所需事实。 -/
@[legal_model] structure WithholdingFacts where
  agentExists : FactStatus
  withheld : FactStatus
  remitted : FactStatus
  returnFiled : FactStatus
  deriving DecidableEq, Repr

/-- 第14条配套第9条：区分无扣缴义务人、应扣未扣、已扣未缴库、已缴库未报送、
已报送未缴库、全部履行与事实待核七类状态，不得互相合并。 -/
@[legal_model] def withholdingState : LegalModel (WithholdingFacts → WithholdingState) :=
  ⟨{ source := .inEdition ⟨"cn_05_002", "2019-01-01"⟩ 14 "1"
       "扣缴义务人每月或者每次预扣、代扣的税款，应当在次月十五日内缴入国库，并向税务机关报送扣缴个人所得税申报表。"
     supporting := [⟨roleAssignment.reading.source, .relatedProvision,
       "是否设有扣缴义务人依第9条第1款判断；第14条只处理已预扣、代扣后的缴库与报送。"⟩]
     methods := [.literal]
     conclusion := "以有无扣缴义务人、是否已扣缴、是否已缴库、是否已报送四项事实区分七类状态，状态之间互不合并。"
     scopeNote := "无扣缴义务人对应第13条第1款；存在扣缴义务人但未扣缴对应第13条第2款，二者期限由既有 IndividualFiling 另核，不在本条重复设定。缴库与报送各自独立。"
     externalFacts := ["是否存在扣缴义务人", "是否已预扣、代扣税款", "是否已缴入国库", "是否已报送扣缴申报表"] },
   fun f => withholdingStateOf f.agentExists f.withheld f.remitted f.returnFiled⟩

theorem withholdingStateOf_noAgent_iff (a w r s : FactStatus) :
    withholdingStateOf a w r s = .noAgent ↔ a = .negated := by
  cases a <;> cases w <;> cases r <;> cases s <;> decide

theorem withholdingStateOf_agentFailed_iff (a w r s : FactStatus) :
    withholdingStateOf a w r s = .agentFailedToWithhold ↔
      a = .established ∧ w = .negated := by
  cases a <;> cases w <;> cases r <;> cases s <;> decide

theorem withholdingStateOf_withheldNotRemitted_iff (a w r s : FactStatus) :
    withholdingStateOf a w r s = .withheldNotRemitted ↔
      a = .established ∧ w = .established ∧ r = .negated ∧ s = .negated := by
  cases a <;> cases w <;> cases r <;> cases s <;> decide

theorem withholdingStateOf_remittedNotFiled_iff (a w r s : FactStatus) :
    withholdingStateOf a w r s = .remittedNotFiled ↔
      a = .established ∧ w = .established ∧ r = .established ∧ s = .negated := by
  cases a <;> cases w <;> cases r <;> cases s <;> decide

theorem withholdingStateOf_filedNotRemitted_iff (a w r s : FactStatus) :
    withholdingStateOf a w r s = .filedNotRemitted ↔
      a = .established ∧ w = .established ∧ r = .negated ∧ s = .established := by
  cases a <;> cases w <;> cases r <;> cases s <;> decide

theorem withholdingStateOf_fullyPerformed_iff (a w r s : FactStatus) :
    withholdingStateOf a w r s = .fullyPerformed ↔
      a = .established ∧ w = .established ∧ r = .established ∧ s = .established := by
  cases a <;> cases w <;> cases r <;> cases s <;> decide

theorem withholdingStateOf_pending_iff (a w r s : FactStatus) :
    withholdingStateOf a w r s = .factsPending ↔
      a = .undetermined ∨ (a = .established ∧ w = .undetermined) ∨
      (a = .established ∧ w = .established ∧ (r = .undetermined ∨ s = .undetermined)) := by
  cases a <;> cases w <;> cases r <;> cases s <;> decide

theorem art14_state_noAgent_iff (f : WithholdingFacts) :
    withholdingState.expected f = .noAgent ↔ f.agentExists = .negated := by
  simp only [withholdingState]
  exact withholdingStateOf_noAgent_iff f.agentExists f.withheld f.remitted f.returnFiled

theorem art14_state_agentFailed_iff (f : WithholdingFacts) :
    withholdingState.expected f = .agentFailedToWithhold ↔
      f.agentExists = .established ∧ f.withheld = .negated := by
  simp only [withholdingState]
  exact withholdingStateOf_agentFailed_iff f.agentExists f.withheld f.remitted f.returnFiled

theorem art14_state_withheldNotRemitted_iff (f : WithholdingFacts) :
    withholdingState.expected f = .withheldNotRemitted ↔
      f.agentExists = .established ∧ f.withheld = .established ∧
        f.remitted = .negated ∧ f.returnFiled = .negated := by
  simp only [withholdingState]
  exact withholdingStateOf_withheldNotRemitted_iff
    f.agentExists f.withheld f.remitted f.returnFiled

theorem art14_state_remittedNotFiled_iff (f : WithholdingFacts) :
    withholdingState.expected f = .remittedNotFiled ↔
      f.agentExists = .established ∧ f.withheld = .established ∧
        f.remitted = .established ∧ f.returnFiled = .negated := by
  simp only [withholdingState]
  exact withholdingStateOf_remittedNotFiled_iff
    f.agentExists f.withheld f.remitted f.returnFiled

theorem art14_state_filedNotRemitted_iff (f : WithholdingFacts) :
    withholdingState.expected f = .filedNotRemitted ↔
      f.agentExists = .established ∧ f.withheld = .established ∧
        f.remitted = .negated ∧ f.returnFiled = .established := by
  simp only [withholdingState]
  exact withholdingStateOf_filedNotRemitted_iff
    f.agentExists f.withheld f.remitted f.returnFiled

theorem art14_state_fullyPerformed_iff (f : WithholdingFacts) :
    withholdingState.expected f = .fullyPerformed ↔
      f.agentExists = .established ∧ f.withheld = .established ∧
        f.remitted = .established ∧ f.returnFiled = .established := by
  simp only [withholdingState]
  exact withholdingStateOf_fullyPerformed_iff
    f.agentExists f.withheld f.remitted f.returnFiled

theorem art14_state_pending_iff (f : WithholdingFacts) :
    withholdingState.expected f = .factsPending ↔
      (f.agentExists = .undetermined) ∨
      (f.agentExists = .established ∧ f.withheld = .undetermined) ∨
      (f.agentExists = .established ∧ f.withheld = .established ∧
        (f.remitted = .undetermined ∨ f.returnFiled = .undetermined)) := by
  simp only [withholdingState]
  exact withholdingStateOf_pending_iff
    f.agentExists f.withheld f.remitted f.returnFiled

/-- 七类状态两两不同。 -/
theorem art14_states_pairwise_distinct :
    WithholdingState.noAgent ≠ .agentFailedToWithhold ∧
    WithholdingState.noAgent ≠ .withheldNotRemitted ∧
    WithholdingState.noAgent ≠ .remittedNotFiled ∧
    WithholdingState.noAgent ≠ .filedNotRemitted ∧
    WithholdingState.noAgent ≠ .fullyPerformed ∧
    WithholdingState.noAgent ≠ .factsPending ∧
    WithholdingState.agentFailedToWithhold ≠ .withheldNotRemitted ∧
    WithholdingState.agentFailedToWithhold ≠ .remittedNotFiled ∧
    WithholdingState.agentFailedToWithhold ≠ .filedNotRemitted ∧
    WithholdingState.agentFailedToWithhold ≠ .fullyPerformed ∧
    WithholdingState.agentFailedToWithhold ≠ .factsPending ∧
    WithholdingState.withheldNotRemitted ≠ .remittedNotFiled ∧
    WithholdingState.withheldNotRemitted ≠ .filedNotRemitted ∧
    WithholdingState.withheldNotRemitted ≠ .fullyPerformed ∧
    WithholdingState.withheldNotRemitted ≠ .factsPending ∧
    WithholdingState.remittedNotFiled ≠ .filedNotRemitted ∧
    WithholdingState.remittedNotFiled ≠ .fullyPerformed ∧
    WithholdingState.remittedNotFiled ≠ .factsPending ∧
    WithholdingState.filedNotRemitted ≠ .fullyPerformed ∧
    WithholdingState.filedNotRemitted ≠ .factsPending ∧
    WithholdingState.fullyPerformed ≠ .factsPending := by
  decide

/-- 应扣未扣与已扣未缴库不可混同：存在扣缴义务人但未扣缴时，不进入缴库/报送状态。 -/
theorem art14_failed_withholding_not_remittance_state (f : WithholdingFacts)
    (h : f.agentExists = .established) (hw : f.withheld = .negated) :
    withholdingState.expected f = .agentFailedToWithhold ∧
    withholdingState.expected f ≠ .withheldNotRemitted ∧
    withholdingState.expected f ≠ .fullyPerformed := by
  have h1 : withholdingState.expected f = .agentFailedToWithhold := by
    rw [art14_state_agentFailed_iff]; exact ⟨h, hw⟩
  exact ⟨h1, by rw [h1]; decide, by rw [h1]; decide⟩

/-- 第14条第2款：汇算清缴退税的办理阶段。 -/
@[legal_model, legal_non_action] inductive RefundApplicant where
  | taxpayer
  | withholdingAgent
  deriving DecidableEq, Repr

attribute [legal_auxiliary "纳税人本人办理汇算清缴退税"] RefundApplicant.taxpayer
attribute [legal_auxiliary "扣缴义务人为纳税人办理汇算清缴退税"] RefundApplicant.withholdingAgent

@[legal_model, legal_non_action] inductive RefundStage where
  | notApplied
  | applicationPending
  | awaitingReview
  | treasuryPending
  | refundCompleted
  deriving DecidableEq, Repr

attribute [legal_auxiliary "尚未提出汇算清缴退税申请"] RefundStage.notApplied
attribute [legal_auxiliary "是否提出申请待核"] RefundStage.applicationPending
attribute [legal_auxiliary "已提出申请，税务机关审核尚未完成"] RefundStage.awaitingReview
attribute [legal_auxiliary "审核已完成，按国库管理规定办理退税尚未完成"] RefundStage.treasuryPending
attribute [legal_auxiliary "审核完成且已按国库管理规定办理退税"] RefundStage.refundCompleted

/-- 第14条第2款：两类办理主体均适用，先经税务机关审核，再按国库管理规定办理退税。 -/
@[legal_model] def refundStage :
    LegalModel (RefundApplicant → FactStatus → FactStatus → FactStatus → RefundStage) :=
  ⟨{ source := .inEdition ⟨"cn_05_002", "2019-01-01"⟩ 14 "2"
       "纳税人办理汇算清缴退税或者扣缴义务人为纳税人办理汇算清缴退税的，税务机关审核后，按照国库管理的有关规定办理退税。"
     methods := [.literal]
     conclusion := "纳税人与扣缴义务人两类主体均可办理；流程为申请、税务机关审核、按国库管理规定办理退税。"
     scopeNote := "只核流程阶段与两类主体范围，不另设审核标准、退税额或退税期限。审核或国库办理未证实完成时停留在相应待办阶段，不据此断定事实上一定未完成。"
     externalFacts := ["是否已提出汇算清缴退税申请", "税务机关审核是否完成", "是否已按国库管理规定办理退税"] },
   fun applicant applied reviewed treasury =>
     let _ := match applicant with | .taxpayer => true | .withholdingAgent => true
     match applied with
     | .negated => .notApplied
     | .undetermined => .applicationPending
     | .established =>
       match reviewed with
       | .established =>
         match treasury with
         | .established => .refundCompleted
         | _ => .treasuryPending
       | _ => .awaitingReview⟩

theorem art14_refund_notApplied_iff (a : RefundApplicant) (ap rv tr : FactStatus) :
    refundStage.expected a ap rv tr = .notApplied ↔ ap = .negated := by
  cases a <;> cases ap <;> cases rv <;> cases tr <;> decide

theorem art14_refund_awaitingReview_iff (a : RefundApplicant) (ap rv tr : FactStatus) :
    refundStage.expected a ap rv tr = .awaitingReview ↔
      ap = .established ∧ rv ≠ .established := by
  cases a <;> cases ap <;> cases rv <;> cases tr <;> decide

theorem art14_refund_completed_iff (a : RefundApplicant) (ap rv tr : FactStatus) :
    refundStage.expected a ap rv tr = .refundCompleted ↔
      ap = .established ∧ rv = .established ∧ tr = .established := by
  cases a <;> cases ap <;> cases rv <;> cases tr <;> decide

theorem art14_refund_applicationPending_iff (a : RefundApplicant) (ap rv tr : FactStatus) :
    refundStage.expected a ap rv tr = .applicationPending ↔ ap = .undetermined := by
  cases a <;> cases ap <;> cases rv <;> cases tr <;> decide

theorem art14_refund_treasuryPending_iff (a : RefundApplicant) (ap rv tr : FactStatus) :
    refundStage.expected a ap rv tr = .treasuryPending ↔
      ap = .established ∧ rv = .established ∧ tr ≠ .established := by
  cases a <;> cases ap <;> cases rv <;> cases tr <;> decide

theorem art14_refund_both_applicants (ap rv tr : FactStatus) :
    refundStage.expected .taxpayer ap rv tr = refundStage.expected .withholdingAgent ap rv tr := by
  cases ap <;> cases rv <;> cases tr <;> rfl

/-! ## 第十五条 跨部门征管协作 -/

/-- 第15条第1款：前两项为协助确认身份、金融账户信息义务，第三项为提供专项附加扣除信息义务。 -/
@[legal_model] def interagencyDuties :
    LegalModel (Bool → Bool → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_002", "2019-01-01"⟩ 15 "1"
       "公安、人民银行、金融监督管理等相关部门应当协助税务机关确认纳税人的身份、金融账户信息。教育、卫生、医疗保障、民政、人力资源社会保障、住房城乡建设、公安、人民银行、金融监督管理等相关部门应当向税务机关提供纳税人子女教育、继续教育、大病医疗、住房贷款利息、住房租金、赡养老人等专项附加扣除信息。"
     methods := [.literal]
     conclusion := "第一句列身份与金融账户信息两项协助确认义务；第二句列专项附加扣除信息提供义务。两句的部门范围分别依各自列举加「等相关部门」核定。"
     scopeNote := "部门范围为开放列举，是否属于该范围由外部事实核定，不自行封闭；只核信息义务是否成立，不判断是否已实际协助或提供。"
     externalFacts := ["是否属于第一句协助确认身份、金融账户信息的有关部门范围", "是否属于第二句提供专项附加扣除信息的有关部门范围"] },
   fun identityScope deductionScope =>
     (FactStatus.ofBool identityScope, FactStatus.ofBool identityScope,
      FactStatus.ofBool deductionScope)⟩

theorem art15_identity_assist_iff (a b : Bool) :
    (interagencyDuties.expected a b).1 = .established ↔ a = true := by
  cases a <;> cases b <;> decide

theorem art15_account_assist_iff (a b : Bool) :
    (interagencyDuties.expected a b).2.1 = .established ↔ a = true := by
  cases a <;> cases b <;> decide

theorem art15_deduction_info_iff (a b : Bool) :
    (interagencyDuties.expected a b).2.2 = .established ↔ b = true := by
  cases a <;> cases b <;> decide

theorem art15_identity_assist_negated_iff (a b : Bool) :
    (interagencyDuties.expected a b).1 = .negated ↔ a = false := by
  cases a <;> cases b <;> decide

theorem art15_account_assist_negated_iff (a b : Bool) :
    (interagencyDuties.expected a b).2.1 = .negated ↔ a = false := by
  cases a <;> cases b <;> decide

theorem art15_deduction_info_negated_iff (a b : Bool) :
    (interagencyDuties.expected a b).2.2 = .negated ↔ b = false := by
  cases a <;> cases b <;> decide

/-- 专项附加扣除信息六项法定列举；“等”保留其他法定情形，不在本枚举内封闭。 -/
@[legal_model, legal_non_action] inductive DeductionInfo where
  | childrenEducation
  | continuingEducation
  | seriousIllnessMedical
  | housingLoanInterest
  | housingRent
  | elderlySupport
  deriving DecidableEq, Repr

@[legal_model] def deductionInfoCatalog : LegalModel (List DeductionInfo) :=
  ⟨{ source := .inEdition ⟨"cn_05_002", "2019-01-01"⟩ 15 "1"
       "教育、卫生、医疗保障、民政、人力资源社会保障、住房城乡建设、公安、人民银行、金融监督管理等相关部门应当向税务机关提供纳税人子女教育、继续教育、大病医疗、住房贷款利息、住房租金、赡养老人等专项附加扣除信息。"
     methods := [.literal]
     conclusion := "逐项列出子女教育、继续教育、大病医疗、住房贷款利息、住房租金、赡养老人六项。"
     scopeNote := "仅列原文六项；句末「等」保留由法律规定的其他专项附加扣除信息，不把本清单当作封闭全集。"
     externalFacts := ["六项之外的法定专项附加扣除信息"] },
   [.childrenEducation, .continuingEducation, .seriousIllnessMedical,
    .housingLoanInterest, .housingRent, .elderlySupport]⟩

@[legal_model] def deductionInfoTerms : LegalModel.EnumerationMapping deductionInfoCatalog where
  entries := [("子女教育", [.childrenEducation]), ("继续教育", [.continuingEducation]),
    ("大病医疗", [.seriousIllnessMedical]), ("住房贷款利息", [.housingLoanInterest]),
    ("住房租金", [.housingRent]), ("赡养老人", [.elderlySupport])]

/-- 第15条第2款的事实：不动产转让核验、转移登记查验、股权变更登记查验。 -/
@[legal_model] structure TransferCheckFacts where
  individualRealEstateTransfer : FactStatus
  taxVerificationDone : FactStatus
  transferRegistrationHandled : FactStatus
  certificateChecked : FactStatus
  individualEquityTransfer : FactStatus
  equityCertificateChecked : FactStatus
  deriving DecidableEq, Repr

/-- 第15条第2款：分别输出（税务机关核验未履行状态，转移登记查验未履行状态，
股权变更登记查验未履行状态）。三者义务主体、对象不同，互不替代。 -/
@[legal_model] def transferCheckDuties :
    LegalModel (TransferCheckFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_002", "2019-01-01"⟩ 15 "2"
       "个人转让不动产的，税务机关应当根据不动产登记等相关信息核验应缴的个人所得税，登记机构办理转移登记时，应当查验与该不动产转让相关的个人所得税的完税凭证。个人转让股权办理变更登记的，市场主体登记机关应当查验与该股权交易相关的个人所得税的完税凭证。"
     methods := [.literal]
     conclusion := "税务机关的核验义务、不动产登记机构的查验义务与市场主体登记机关的股权变更登记查验义务分别判断：义务仅在相应转让或登记环节发生时成立。"
     scopeNote := "只核义务是否成立及是否未履行，不设未查验的私法效力，更不能仅因未查验即推出交易无效；纳税义务是否发生另按实体条款核定。"
     externalFacts := ["是否个人转让不动产", "税务机关是否已核验", "登记机构是否办理转移登记、是否已查验完税凭证", "是否个人转让股权办理变更登记、市场主体登记机关是否已查验完税凭证"] },
   fun f =>
     (f.individualRealEstateTransfer.and f.taxVerificationDone.not,
      (f.individualRealEstateTransfer.and f.transferRegistrationHandled).and
        f.certificateChecked.not,
      f.individualEquityTransfer.and f.equityCertificateChecked.not)⟩

theorem art15_tax_verification_breach_iff (f : TransferCheckFacts) :
    (transferCheckDuties.expected f).1 = .established ↔
      f.individualRealEstateTransfer = .established ∧ f.taxVerificationDone = .negated := by
  simp [transferCheckDuties, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff]

theorem art15_transfer_check_breach_iff (f : TransferCheckFacts) :
    (transferCheckDuties.expected f).2.1 = .established ↔
      f.individualRealEstateTransfer = .established ∧
      f.transferRegistrationHandled = .established ∧
      f.certificateChecked = .negated := by
  simp [transferCheckDuties, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, and_assoc]

/-- 办理转移登记本身不等于个人转让不动产；非个人转让或事实待核时不误报查验违反。 -/
theorem art15_transfer_check_requires_individual_transfer :
    (transferCheckDuties.expected
      ⟨.negated, .negated, .established, .negated, .negated, .negated⟩).2.1 = .negated ∧
    (transferCheckDuties.expected
      ⟨.undetermined, .negated, .established, .negated, .negated, .negated⟩).2.1 = .undetermined ∧
    (transferCheckDuties.expected
      ⟨.established, .negated, .established, .negated, .negated, .negated⟩).2.1 = .established := by
  decide

theorem art15_equity_check_breach_iff (f : TransferCheckFacts) :
    (transferCheckDuties.expected f).2.2 = .established ↔
      f.individualEquityTransfer = .established ∧ f.equityCertificateChecked = .negated := by
  simp [transferCheckDuties, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff]

theorem art15_tax_verification_negated_iff (f : TransferCheckFacts) :
    (transferCheckDuties.expected f).1 = .negated ↔
      f.individualRealEstateTransfer = .negated ∨ f.taxVerificationDone = .established := by
  simp [transferCheckDuties, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art15_transfer_check_negated_iff (f : TransferCheckFacts) :
    (transferCheckDuties.expected f).2.1 = .negated ↔
      f.individualRealEstateTransfer = .negated ∨
      f.transferRegistrationHandled = .negated ∨
      f.certificateChecked = .established := by
  simp [transferCheckDuties, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff, or_assoc]

theorem art15_equity_check_negated_iff (f : TransferCheckFacts) :
    (transferCheckDuties.expected f).2.2 = .negated ↔
      f.individualEquityTransfer = .negated ∨ f.equityCertificateChecked = .established := by
  simp [transferCheckDuties, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

/-- 未查验时各义务分别独立：税务机关未核验不因登记机构已查验而成立违反，反之亦然。 -/
theorem art15_check_components_independent :
    (transferCheckDuties.expected ⟨.established, .negated, .established, .established,
      .negated, .negated⟩).1 = .established ∧
    (transferCheckDuties.expected ⟨.established, .negated, .established, .established,
      .negated, .negated⟩).2.1 = .negated ∧
    (transferCheckDuties.expected ⟨.established, .established, .established, .negated,
      .negated, .negated⟩).2.1 = .established ∧
    (transferCheckDuties.expected ⟨.established, .established, .established, .established,
      .established, .negated⟩).2.2 = .established := by decide

/-- 登记查验的法律后果类型：明确把「仅因未查验即交易无效」列为不可达结论。 -/
@[legal_model, legal_non_action] inductive RegistryCheckEffect where
  | checkCompleted
  | checkOutstanding
  | transactionInvalidByNonCheck
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "已查验完税凭证"] RegistryCheckEffect.checkCompleted
attribute [legal_auxiliary "未查验：查验义务未履行，仍可依法补正"] RegistryCheckEffect.checkOutstanding
attribute [legal_auxiliary "仅因未查验完税凭证即认定交易无效：第15条未设此效果，模型不可达"] RegistryCheckEffect.transactionInvalidByNonCheck
attribute [legal_auxiliary "查验事实待核"] RegistryCheckEffect.unknown

/-- 第15条第2款的查验效果：已查验、未查验（义务未履行）或待核，不产生交易无效。 -/
@[legal_model] def registryCheckEffect : LegalModel (FactStatus → RegistryCheckEffect) :=
  ⟨{ source := .inEdition ⟨"cn_05_002", "2019-01-01"⟩ 15 "2"
       "个人转让不动产的，税务机关应当根据不动产登记等相关信息核验应缴的个人所得税，登记机构办理转移登记时，应当查验与该不动产转让相关的个人所得税的完税凭证。个人转让股权办理变更登记的，市场主体登记机关应当查验与该股权交易相关的个人所得税的完税凭证。"
     methods := [.literal]
     conclusion := "查验状态只区分已查验、未查验与待核；未查验表示查验义务未履行，条文未规定其导致交易无效。"
     scopeNote := "本条只设查验义务，未规定未查验的民事效力后果；不得把未查验直接推导为交易无效。输入域限于第15条第2款查验义务已触发的登记环节（个人转让不动产办理转移登记、个人转让股权办理变更登记）；企业间转移登记等未触发情形不适用本模型，其义务未发生应读取 transferCheckDuties 的前置分量。"
     externalFacts := ["前提：该查验义务已由第15条第2款触发（否则不在本模型输入域）", "登记机构或市场主体登记机关是否已查验完税凭证"] },
   fun checked => match checked with
     | .established => .checkCompleted
     | .negated => .checkOutstanding
     | .undetermined => .unknown⟩

theorem art15_registry_effect_iff (c : FactStatus) :
    (registryCheckEffect.expected c = .checkCompleted ↔ c = .established) ∧
    (registryCheckEffect.expected c = .checkOutstanding ↔ c = .negated) ∧
    (registryCheckEffect.expected c = .unknown ↔ c = .undetermined) := by
  cases c <;> decide

/-- 核心反例：仅因登记机关未查验完税凭证，不得推出交易无效。 -/
theorem art15_unchecked_no_invalidity (c : FactStatus) :
    registryCheckEffect.expected c ≠ .transactionInvalidByNonCheck ∧
    (registryCheckEffect.expected .negated = .checkOutstanding) := by
  cases c <;> decide

/-- 第15条第3款的事实：遵守本法情况是否已依法认定、是否有法定依据、是否已纳入信用系统、是否已实施联合激励或惩戒。 -/
@[legal_model] structure CreditFacts where
  complianceDetermined : FactStatus
  lawfulBasis : FactStatus
  includedInCreditSystem : FactStatus
  jointMeasureImplemented : FactStatus
  deriving DecidableEq, Repr

/-- 第15条第3款：依法将遵守本法情况纳入信用信息系统并实施联合激励或者惩戒。
两项义务分别输出：第一项为纳入信用信息系统的义务状态，第二项为实施联合激励或惩戒的义务状态。 -/
@[legal_model] def creditHandling :
    LegalModel (CreditFacts → DutyStatus × DutyStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_002", "2019-01-01"⟩ 15 "3"
       "有关部门依法将纳税人、扣缴义务人遵守本法的情况纳入信用信息系统，并实施联合激励或者惩戒。"
     methods := [.literal]
     conclusion := "纳入信用信息系统与实施联合激励或惩戒均以依法认定遵守本法情况为前提；纳税人、扣缴义务人均可涉及。"
     scopeNote := "「依法」要求法定依据并已认定遵守情况；信息尚未认定或依据待核时不认定义务已成立，更不因此认定违法或偷税。只核本款信用措施义务，不设其他处罚。"
     externalFacts := ["纳税人或扣缴义务人遵守本法的情况是否已依法认定", "是否具备法定依据", "是否已纳入信用信息系统", "是否已实施联合激励或者惩戒"] },
   fun f =>
     let trigger := f.complianceDetermined.and f.lawfulBasis
     (dutyStatusOf trigger f.includedInCreditSystem,
      dutyStatusOf trigger f.jointMeasureImplemented)⟩

theorem art15_credit_breach_iff (f : CreditFacts) :
    (creditHandling.expected f).1 = .breached ↔
      f.complianceDetermined = .established ∧ f.lawfulBasis = .established ∧
        f.includedInCreditSystem = .negated := by
  simp [creditHandling, dutyStatusOf_breached_iff, FactStatus.and_eq_established_iff, and_assoc]

theorem art15_credit_measure_breach_iff (f : CreditFacts) :
    (creditHandling.expected f).2 = .breached ↔
      f.complianceDetermined = .established ∧ f.lawfulBasis = .established ∧
        f.jointMeasureImplemented = .negated := by
  simp [creditHandling, dutyStatusOf_breached_iff, FactStatus.and_eq_established_iff, and_assoc]

theorem art15_credit_no_lawful_basis_not_triggered (f : CreditFacts)
    (h : f.lawfulBasis = .negated) :
    creditHandling.expected f =
      (DutyStatus.notTriggered, DutyStatus.notTriggered) := by
  rcases f with ⟨c, l, i, m⟩
  simp only at h
  subst h
  cases c <;> cases i <;> cases m <;> decide

theorem art15_credit_performed_iff (f : CreditFacts) :
    (creditHandling.expected f).1 = .performed ↔
      f.complianceDetermined = .established ∧ f.lawfulBasis = .established ∧
        f.includedInCreditSystem = .established := by
  simp [creditHandling, dutyStatusOf_performed_iff, FactStatus.and_eq_established_iff, and_assoc]

theorem art15_credit_notTriggered_iff (f : CreditFacts) :
    (creditHandling.expected f).1 = .notTriggered ↔
      f.complianceDetermined = .negated ∨ f.lawfulBasis = .negated := by
  simp [creditHandling, dutyStatusOf_notTriggered_iff, FactStatus.and_eq_negated_iff]

theorem art15_credit_pending_iff (f : CreditFacts) :
    (creditHandling.expected f).1 = .pending ↔
      ((f.complianceDetermined = .undetermined ∧ f.lawfulBasis ≠ .negated) ∨
       (f.complianceDetermined ≠ .negated ∧ f.lawfulBasis = .undetermined) ∨
       (f.complianceDetermined = .established ∧ f.lawfulBasis = .established ∧
         f.includedInCreditSystem = .undetermined)) := by
  rcases f with ⟨c, l, i, m⟩
  cases c <;> cases l <;> cases i <;> cases m <;> decide

theorem art15_credit_measure_performed_iff (f : CreditFacts) :
    (creditHandling.expected f).2 = .performed ↔
      f.complianceDetermined = .established ∧ f.lawfulBasis = .established ∧
        f.jointMeasureImplemented = .established := by
  simp [creditHandling, dutyStatusOf_performed_iff, FactStatus.and_eq_established_iff, and_assoc]

theorem art15_credit_measure_notTriggered_iff (f : CreditFacts) :
    (creditHandling.expected f).2 = .notTriggered ↔
      f.complianceDetermined = .negated ∨ f.lawfulBasis = .negated := by
  simp [creditHandling, dutyStatusOf_notTriggered_iff, FactStatus.and_eq_negated_iff]

theorem art15_credit_measure_pending_iff (f : CreditFacts) :
    (creditHandling.expected f).2 = .pending ↔
      ((f.complianceDetermined = .undetermined ∧ f.lawfulBasis ≠ .negated) ∨
       (f.complianceDetermined ≠ .negated ∧ f.lawfulBasis = .undetermined) ∨
       (f.complianceDetermined = .established ∧ f.lawfulBasis = .established ∧
         f.jointMeasureImplemented = .undetermined)) := by
  rcases f with ⟨c, l, i, m⟩
  cases c <;> cases l <;> cases i <;> cases m <;> decide

/-- 偷税认定评估类型：明确把「仅凭信息缺失即认定偷税」列为不可达结论。 -/
@[legal_model, legal_non_action] inductive EvasionAssessment where
  | noBasis
  | insufficientEvidence
  | independentDetermination
  | evasionFromInfoMissingOnly
  | pending
  deriving DecidableEq, Repr

attribute [legal_auxiliary "无信息缺失亦无独立认定依据"] EvasionAssessment.noBasis
attribute [legal_auxiliary "仅存在信息缺失，不足以认定偷税"] EvasionAssessment.insufficientEvidence
attribute [legal_auxiliary "另有独立证据依法认定偷税"] EvasionAssessment.independentDetermination
attribute [legal_auxiliary "仅凭信息缺失即认定偷税：第15条未设此效果，模型不可达"] EvasionAssessment.evasionFromInfoMissingOnly
attribute [legal_auxiliary "独立认定依据待核"] EvasionAssessment.pending

/-- 第15条不把信息缺失直接当作偷税或违法成立；偷税认定须另有独立依据。 -/
@[legal_model] def evasionAssessment : LegalModel (FactStatus → FactStatus → EvasionAssessment) :=
  ⟨{ source := .inEdition ⟨"cn_05_002", "2019-01-01"⟩ 15 "1"
       "教育、卫生、医疗保障、民政、人力资源社会保障、住房城乡建设、公安、人民银行、金融监督管理等相关部门应当向税务机关提供纳税人子女教育、继续教育、大病医疗、住房贷款利息、住房租金、赡养老人等专项附加扣除信息。"
     methods := [.literal]
     conclusion := "第15条只设信息提供与查验义务，不把信息缺失当作偷税或违法成立；偷税认定须有独立证据。"
     scopeNote := "信息缺失本身仅构成证据不足，不能直接推出偷税成立；是否另有独立认定依据由外部事实核定。"
     externalFacts := ["是否存在信息缺失", "是否另有独立证据依法认定偷税"] },
   fun infoMissing independentGround =>
     match independentGround with
     | .established => .independentDetermination
     | .undetermined => .pending
     | .negated =>
       match infoMissing with
       | .negated => .noBasis
       | .established => .insufficientEvidence
       | .undetermined => .pending⟩

/-- 核心反例：仅凭信息缺失不得认定偷税。 -/
theorem art15_missing_info_no_evasion (m g : FactStatus) :
    evasionAssessment.expected m g ≠ .evasionFromInfoMissingOnly := by
  cases m <;> cases g <;> decide

theorem art15_evasion_independent_iff (m g : FactStatus) :
    evasionAssessment.expected m g = .independentDetermination ↔ g = .established := by
  cases m <;> cases g <;> decide

theorem art15_evasion_noBasis_iff (m g : FactStatus) :
    evasionAssessment.expected m g = .noBasis ↔ m = .negated ∧ g = .negated := by
  cases m <;> cases g <;> decide

theorem art15_evasion_insufficient_iff (m g : FactStatus) :
    evasionAssessment.expected m g = .insufficientEvidence ↔
      m = .established ∧ g = .negated := by
  cases m <;> cases g <;> decide

theorem art15_evasion_pending_iff (m g : FactStatus) :
    evasionAssessment.expected m g = .pending ↔
      g = .undetermined ∨ (m = .undetermined ∧ g = .negated) := by
  cases m <;> cases g <;> decide

theorem art15_evasion_missing_only_insufficient (g : FactStatus) (hg : g = .negated) :
    evasionAssessment.expected .established g = .insufficientEvidence := by
  simp [evasionAssessment, hg]

-- 锁定各模型的条、款与施行版本，防止条号或款次被误改（同时用于捕获条号变异）。
example :
    roleAssignment.provision = ⟨.registered "cn_05_002", "2019-01-01", .ordinary 9, "1"⟩ ∧
    taxpayerIdDesignation.provision = ⟨.registered "cn_05_002", "2019-01-01", .ordinary 9, "2"⟩ ∧
    idProvisionDuty.provision = ⟨.registered "cn_05_002", "2019-01-01", .ordinary 9, "2"⟩ ∧
    statutoryRemittanceDeadline.provision = ⟨.registered "cn_05_002", "2019-01-01", .ordinary 14, "1"⟩ ∧
    actualRemittanceDeadline.provision = ⟨.registered "cn_05_002", "2019-01-01", .ordinary 14, "1"⟩ ∧
    remittanceAndFiling.provision = ⟨.registered "cn_05_002", "2019-01-01", .ordinary 14, "1"⟩ ∧
    withholdingState.provision = ⟨.registered "cn_05_002", "2019-01-01", .ordinary 14, "1"⟩ ∧
    refundStage.provision = ⟨.registered "cn_05_002", "2019-01-01", .ordinary 14, "2"⟩ ∧
    interagencyDuties.provision = ⟨.registered "cn_05_002", "2019-01-01", .ordinary 15, "1"⟩ ∧
    deductionInfoCatalog.provision = ⟨.registered "cn_05_002", "2019-01-01", .ordinary 15, "1"⟩ ∧
    transferCheckDuties.provision = ⟨.registered "cn_05_002", "2019-01-01", .ordinary 15, "2"⟩ ∧
    registryCheckEffect.provision = ⟨.registered "cn_05_002", "2019-01-01", .ordinary 15, "2"⟩ ∧
    creditHandling.provision = ⟨.registered "cn_05_002", "2019-01-01", .ordinary 15, "3"⟩ ∧
    evasionAssessment.provision = ⟨.registered "cn_05_002", "2019-01-01", .ordinary 15, "1"⟩ := by
  decide

end CnLaw.Semantics.Economic.Taxation.IndividualTaxAdministration
