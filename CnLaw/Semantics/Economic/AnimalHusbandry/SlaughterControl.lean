import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国畜牧法第65、67、89、90条 · 定点屠宰与企业退出

2022-10-30 修订，2023-03-01 施行。先核对单次屠宰是否受定点管理，再区分未经定点
的转致和企业丧失条件后的分阶段措施。期限用同一日序上的有效末日，证据未明保留待定。
-/

namespace CnLaw.Semantics.Economic.AnimalHusbandry.SlaughterControl
open CnLaw CnLaw.Organization

@[legal_source] def designationText : LawSource.SourceText :=
  LawSource.SourceText.inEdition ⟨"cn_05_037", "2022-10-30"⟩ (.ordinary 65) "1"
    "国家实行生猪定点屠宰制度。对生猪以外的其他畜禽可以实行定点屠宰，具体办法由省、自治区、直辖市制定。农村地区个人自宰自食的除外。"

/-- 已认定为畜禽的一次屠宰。地方措施指适用于该地、该种类的有效定点制度。 -/
@[legal_model] structure Activity where
  pig : FactStatus
  localRegime : FactStatus
  rural : FactStatus
  individual : FactStatus
  selfSlaughter : FactStatus
  ownConsumption : FactStatus

/-- 生猪直接纳入。种类待查但当地其余可能种类均纳入时，结论仍确定。 -/
@[legal_model] def enterpriseRegime (pig localRegime : FactStatus) : FactStatus :=
  pig.or localRegime

/-- 末句例外是否也及于生猪，由读法显式指定。 -/
@[legal_model] def required (includesPigs : Bool) (x : Activity) : FactStatus :=
  let exempt := (x.rural.and x.individual).and (x.selfSlaughter.and x.ownConsumption)
  if includesPigs then (enterpriseRegime x.pig x.localRegime).and exempt.not
  else x.pig.or (x.localRegime.and exempt.not)

@[legal_model] def designationRule := designationText.literalModel
  "生猪实行定点，其他畜禽取决于省级具体办法。末句独立成句，按全款例外处理。"
  "仅判断该次行为是否须定点，企业本身的条件另核。种类未定时地方输入须覆盖可能的非猪种类。"
  (required true, enterpriseRegime)
  (externalFacts := ["畜禽种类、适用的省级措施、农村地区、个人、自宰、自食。"])

@[legal_model] def adjacentRule := designationText.literalModel
  "仅作句法对照，假设末句只修饰紧邻的其他畜禽。"
  "《生猪屠宰管理条例》第2条第2款已明示农村地区个人自宰自食例外，不以该对照推导生猪执法结论。" (required false)

theorem required_iff (x : Activity) :
    required true x = .established ↔
      (x.pig = .established ∨ x.localRegime = .established) ∧
      ((x.rural = .negated ∨ x.individual = .negated) ∨
        x.selfSlaughter = .negated ∨ x.ownConsumption = .negated) := by
  simp [required, enterpriseRegime, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem required_negated_iff (x : Activity) :
    required true x = .negated ↔
      (x.pig = .negated ∧ x.localRegime = .negated) ∨
      ((x.rural = .established ∧ x.individual = .established) ∧
       (x.selfSlaughter = .established ∧ x.ownConsumption = .established)) := by
  simp [required, enterpriseRegime, FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

theorem adjacent_required_iff (x : Activity) :
    required false x = .established ↔ x.pig = .established ∨
      (x.localRegime = .established ∧
        ((x.rural = .negated ∨ x.individual = .negated) ∨
         x.selfSlaughter = .negated ∨ x.ownConsumption = .negated)) := by
  simp [required, FactStatus.or_eq_established_iff, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem adjacent_negated_iff (x : Activity) :
    required false x = .negated ↔
      x.pig = .negated ∧ (x.localRegime = .negated ∨
        ((x.rural = .established ∧ x.individual = .established) ∧
         (x.selfSlaughter = .established ∧ x.ownConsumption = .established))) := by
  simp [required, FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

/-- 限定在农村个人自宰自食的生猪上，例外指代改变定点结论。 -/
theorem exception_disagreement :
    Interpretation.DisagreeOn (fun x : Activity => x.pig = .established ∧
      x.rural = .established ∧ x.individual = .established ∧
      x.selfSlaughter = .established ∧ x.ownConsumption = .established)
      (fun x => required false x = .established) (fun x => required true x = .established) := by
  refine ⟨⟨.established, .undetermined, .established, .established, .established,
    .established⟩, ?_⟩
  decide

@[legal_source] def planningText : LawSource.SourceText :=
  LawSource.SourceText.inEdition ⟨"cn_05_037", "2022-10-30"⟩ (.ordinary 65) "2"
    "省、自治区、直辖市人民政府应当按照科学布局、集中屠宰、有利流通、方便群众的原则，结合畜禽养殖、动物疫病防控和畜禽产品消费等实际情况，制定畜禽屠宰行业发展规划并组织实施。"

/-- 省级政府规划审查。各项依据须实际纳入考虑，其他相关情况留作开放输入。 -/
@[legal_model] structure Planning where
  scientificLayout : FactStatus
  centralized : FactStatus
  circulation : FactStatus
  convenience : FactStatus
  farming : FactStatus
  diseaseControl : FactStatus
  consumption : FactStatus
  otherRelevant : FactStatus
  adopted : FactStatus
  implemented : FactStatus

@[legal_model] def planning (p : Planning) : FactStatus :=
  let principles := (p.scientificLayout.and p.centralized).and (p.circulation.and p.convenience)
  let context := (p.farming.and p.diseaseControl).and (p.consumption.and p.otherRelevant)
  (principles.and context).and (p.adopted.and p.implemented)

@[legal_model] def planningRule := planningText.literalModel
  "省级政府既要依原则结合实际制定规划，又要组织实施。"
  "其他相关情况按个案确认已充分考虑或无遗漏。行业规划不替代具体定点办法。" planning

theorem planning_iff (p : Planning) :
    planning p = .established ↔
      (((p.scientificLayout = .established ∧ p.centralized = .established) ∧
        p.circulation = .established ∧ p.convenience = .established) ∧
       ((p.farming = .established ∧ p.diseaseControl = .established) ∧
        p.consumption = .established ∧ p.otherRelevant = .established)) ∧
      p.adopted = .established ∧ p.implemented = .established := by
  simp only [planning, FactStatus.and_eq_established_iff]

theorem planning_negated_iff (p : Planning) :
    planning p = .negated ↔
      (((p.scientificLayout = .negated ∨ p.centralized = .negated) ∨
        p.circulation = .negated ∨ p.convenience = .negated) ∨
       ((p.farming = .negated ∨ p.diseaseControl = .negated) ∨
        p.consumption = .negated ∨ p.otherRelevant = .negated)) ∨
      p.adopted = .negated ∨ p.implemented = .negated := by
  simp only [planning, FactStatus.and_eq_negated_iff]

@[legal_source] def conditionsText : LawSource.SourceText :=
  LawSource.SourceText.inEdition ⟨"cn_05_037", "2022-10-30"⟩ (.ordinary 67) "1"
    "畜禽屠宰企业应当具备下列条件：\n（一）有与屠宰规模相适应、水质符合国家规定标准的用水供应条件；\n（二）有符合国家规定的设施设备和运载工具；\n（三）有依法取得健康证明的屠宰技术人员；\n（四）有经考核合格的兽医卫生检验人员；\n（五）依法取得动物防疫条件合格证和其他法律法规规定的证明文件。"

/-- 同一企业同一时点的五项条件。水量规模与水质、设备与运载工具、两类证明分别核实。 -/
@[legal_model] structure Inspection where
  waterCapacity : FactStatus
  waterQuality : FactStatus
  equipment : FactStatus
  vehicles : FactStatus
  techniciansWithHealthProof : FactStatus
  qualifiedInspectors : FactStatus
  preventionCertificate : FactStatus
  otherRequiredDocuments : FactStatus

@[legal_model] def meets (x : Inspection) : FactStatus :=
  let water := x.waterCapacity.and x.waterQuality
  let facilities := x.equipment.and x.vehicles
  let staff := x.techniciansWithHealthProof.and x.qualifiedInspectors
  let papers := x.preventionCertificate.and x.otherRequiredDocuments
  (water.and facilities).and (staff.and papers)

@[legal_model] def conditionsRule := conditionsText.literalModel
  "五项条件须齐备。任一子条件明确不合即足以否定齐备，其余缺证保留待定。"
  "限第67条。其他依法所需文件须全备，无其他要求且已核实时该字段成立。" meets
  (externalFacts := ["国家标准、规模适配、健康证明、考核记录、防疫条件合格证和其他法定证明。"])

theorem meets_iff (x : Inspection) :
    meets x = .established ↔
      ((x.waterCapacity = .established ∧ x.waterQuality = .established) ∧
        x.equipment = .established ∧ x.vehicles = .established) ∧
      ((x.techniciansWithHealthProof = .established ∧ x.qualifiedInspectors = .established) ∧
        x.preventionCertificate = .established ∧ x.otherRequiredDocuments = .established) := by
  simp only [meets, FactStatus.and_eq_established_iff]

theorem deficiency_iff (x : Inspection) :
    meets x = .negated ↔
      ((x.waterCapacity = .negated ∨ x.waterQuality = .negated) ∨
        x.equipment = .negated ∨ x.vehicles = .negated) ∨
      ((x.techniciansWithHealthProof = .negated ∨ x.qualifiedInspectors = .negated) ∨
        x.preventionCertificate = .negated ∨ x.otherRequiredDocuments = .negated) := by
  simp only [meets, FactStatus.and_eq_negated_iff]

@[legal_source] def referralText : LawSource.SourceText :=
  LawSource.SourceText.inEdition ⟨"cn_05_037", "2022-10-30"⟩ (.ordinary 89) "1"
    "违反本法规定，未经定点从事畜禽屠宰活动的，依照有关法律法规的规定处理、处罚。"

/-- Activity 记录实际发生的屠宰，是否已获定点另查。 -/
@[legal_model] def referral (includesPigs : Bool) (x : Activity)
    (designated : FactStatus) : FactStatus :=
  (required includesPigs x).and designated.not

@[legal_model] def referralRule := referralText.literalModel
  "须定点且未经定点才转致其他法律法规处理处罚。"
  "只核本法转致入口，不确定所引罚种或金额。" referral
  (methods := [.literal, .systematic])
  (supporting := [⟨designationText, .relatedProvision, "定点范围及农村个人例外。"⟩])

theorem referral_iff (b : Bool) (x : Activity) (d : FactStatus) :
    referral b x d = .established ↔ required b x = .established ∧ d = .negated := by
  simp only [referral, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem referral_pending (b : Bool) (x : Activity) (d : FactStatus) :
    referral b x d = .undetermined ↔
      (required b x = .undetermined ∧ d ≠ .established) ∨
      (required b x = .established ∧ d = .undetermined) := by
  unfold referral
  cases required b x <;> cases d <;> decide

/-- 已知非猪时，两种读法对该次定点义务及转致均一致，包括待核。 -/
theorem nonpig_agreement (x : Activity) (d : FactStatus) (h : x.pig = .negated) :
    required false x = required true x ∧ referral false x d = referral true x d := by
  simp [referral, required, enterpriseRegime, h, FactStatus.negated_or]

@[legal_source] def enforcementText : LawSource.SourceText :=
  LawSource.SourceText.inEdition ⟨"cn_05_037", "2022-10-30"⟩ (.ordinary 90) "1"
    "县级以上地方人民政府农业农村主管部门发现畜禽屠宰企业不再具备本法规定条件的，应当责令停业整顿，并限期整改；逾期仍未达到本法规定条件的，责令关闭，对实行定点屠宰管理的，由发证机关依法吊销定点屠宰证书。"

/-- 第90条针对同一企业同次整改。发现主体须为县级以上地方政府农业农村主管部门。
末日由有效整改决定和适用期间规则确定。复查输入为该整改案件的持续欠缺核查。 -/
@[legal_model] structure CaseFile where
  formerlyQualified : FactStatus
  discoveredByAuthority : FactStatus
  initial : Inspection
  correctionOrdered : FactStatus
  lastDay : Option Nat
  reviewDay : Nat
  review : Inspection
  pig : FactStatus
  localRegime : FactStatus

/-- 责令停业整顿并限期整改的触发条件。 -/
@[legal_model] def rectify (c : CaseFile) : FactStatus :=
  (c.formerlyQualified.and c.discoveredByAuthority).and (meets c.initial).not

@[legal_model] def overdue (day : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some last => .ofBool (decide (last < day))

/-- 责令关闭限于同次整改逾期仍不合格。 -/
@[legal_model] def closeOrder (c : CaseFile) : FactStatus :=
  (rectify c).and (c.correctionOrdered.and
    ((overdue c.reviewDay c.lastDay).and (meets c.review).not))

/-- 发证机关吊销定点屠宰证书的法定分支，证书实际存在与执行情况另查。 -/
@[legal_model] def revocation (c : CaseFile) : FactStatus :=
  (closeOrder c).and (enterpriseRegime c.pig c.localRegime)

@[legal_model] def enforcementRule := enforcementText.literalModel
  "发现原具条件的企业丧失条件，须停业整顿并限期整改。逾期仍不达标须关闭，受定点管理时另由发证机关吊证。"
  "按第67条所列条件审查。末日当天不算逾期。只输出措施触发状态，不推断已作出处分。"
  (rectify, overdue, closeOrder, revocation)
  (methods := [.literal, .systematic])
  (supporting := [⟨conditionsText, .relatedProvision, "初查和复查采用同组企业条件。"⟩,
    ⟨designationText, .relatedProvision, "企业定点管理范围。"⟩])
  (externalFacts := ["原具条件、主管机关发现、有效整改命令及末日、同案复查日和持续不达标证据。"])

theorem rectify_iff (c : CaseFile) :
    rectify c = .established ↔
      (c.formerlyQualified = .established ∧ c.discoveredByAuthority = .established) ∧
      meets c.initial = .negated := by
  simp only [rectify, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem rectify_negated_iff (c : CaseFile) :
    rectify c = .negated ↔
      (c.formerlyQualified = .negated ∨ c.discoveredByAuthority = .negated) ∨
      meets c.initial = .established := by
  simp only [rectify, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem overdue_iff (day : Nat) (last : Option Nat) :
    overdue day last = .established ↔ ∃ n, last = some n ∧ n < day := by
  cases last with
  | none => simp [overdue]
  | some n => by_cases h : n < day <;> simp [overdue, FactStatus.ofBool, h]

theorem overdue_negated_iff (day : Nat) (last : Option Nat) :
    overdue day last = .negated ↔ ∃ n, last = some n ∧ day ≤ n := by
  cases last with
  | none => simp [overdue]
  | some n => by_cases h : n < day <;> simp [overdue, FactStatus.ofBool, h, ← Nat.not_lt]

theorem last_day_boundary (n : Nat) :
    overdue n (some n) = .negated ∧ overdue (n + 1) (some n) = .established ∧
      overdue n none = .undetermined := by
  simp [overdue, FactStatus.ofBool]

theorem closure_iff (c : CaseFile) :
    closeOrder c = .established ↔
      rectify c = .established ∧ c.correctionOrdered = .established ∧
      (∃ n, c.lastDay = some n ∧ n < c.reviewDay) ∧ meets c.review = .negated := by
  simp only [closeOrder, FactStatus.and_eq_established_iff, overdue_iff,
    FactStatus.not_eq_established_iff]

theorem closure_negated_iff (c : CaseFile) :
    closeOrder c = .negated ↔
      rectify c = .negated ∨ c.correctionOrdered = .negated ∨
      (∃ n, c.lastDay = some n ∧ c.reviewDay ≤ n) ∨ meets c.review = .established := by
  simp only [closeOrder, FactStatus.and_eq_negated_iff, overdue_negated_iff,
    FactStatus.not_eq_negated_iff]

theorem missing_deadline (c : CaseFile) (h : rectify c = .established)
    (o : c.correctionOrdered = .established) (r : meets c.review = .negated)
    (u : c.lastDay = none) : closeOrder c = .undetermined := by
  rw [closeOrder, h, o, r, u]
  rfl

/-- 对任何已经进入整改且复查仍不达标的案件，末日与次日给出相反结果。 -/
theorem closure_boundary (c : CaseFile) (n : Nat) (h : rectify c = .established)
    (o : c.correctionOrdered = .established) (r : meets c.review = .negated) :
    closeOrder { c with lastDay := some n, reviewDay := n } = .negated ∧
    closeOrder { c with lastDay := some n, reviewDay := n + 1 } = .established := by
  have same (d : Nat) : rectify { c with lastDay := some n, reviewDay := d } = .established := h
  simp only [closeOrder, same]
  simp only [o, r, (last_day_boundary n).1, (last_day_boundary n).2.1]
  decide

theorem revocation_iff (c : CaseFile) :
    revocation c = .established ↔ closeOrder c = .established ∧
      (c.pig = .established ∨ c.localRegime = .established) := by
  simp only [revocation, enterpriseRegime, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff]

theorem revocation_negated_iff (c : CaseFile) :
    revocation c = .negated ↔ closeOrder c = .negated ∨
      (c.pig = .negated ∧ c.localRegime = .negated) := by
  simp only [revocation, enterpriseRegime, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff]

/-- 公开入口的分量绑定：单次行为和企业制度各自保留全部三态。 -/
theorem designation_expected :
    designationRule.expected = (required true, enterpriseRegime) := by rfl

/-- 四个公开分量按整改、期限、关闭、吊证排列，适用于全部案件和日期。 -/
theorem enforcement_expected :
    enforcementRule.expected = (rectify, overdue, closeOrder, revocation) := by rfl

/-- 其余公开规则也绑定到各自的法律判断，避免错接。 -/
theorem other_expected :
    adjacentRule.expected = required false ∧ planningRule.expected = planning ∧
    conditionsRule.expected = meets ∧ referralRule.expected = referral := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 公开关闭、吊证分量以原始事实刻画，明确否定优先于待核。 -/
theorem enforcement_public_conditions (c : CaseFile) :
    (enforcementRule.expected.2.2.1 c = .established ↔
      ((c.formerlyQualified = .established ∧ c.discoveredByAuthority = .established) ∧
        meets c.initial = .negated) ∧ c.correctionOrdered = .established ∧
      (∃ n, c.lastDay = some n ∧ n < c.reviewDay) ∧ meets c.review = .negated) ∧
    (enforcementRule.expected.2.2.2 c = .negated ↔
      ((c.formerlyQualified = .negated ∨ c.discoveredByAuthority = .negated) ∨
        meets c.initial = .established) ∨ c.correctionOrdered = .negated ∨
      (∃ n, c.lastDay = some n ∧ c.reviewDay ≤ n) ∨ meets c.review = .established ∨
      (c.pig = .negated ∧ c.localRegime = .negated)) := by
  change (closeOrder c = .established ↔ _) ∧ (revocation c = .negated ↔ _)
  rw [closure_iff, rectify_iff, revocation_negated_iff, closure_negated_iff,
    rectify_negated_iff]
  simp only [or_assoc, and_self]

/-- 主引条款与转致、执法的附引按法源顺序固定。 -/
theorem rule_sources :
    let cite := fun (n : Nat) (p : String) =>
      (⟨.registered "cn_05_037", "2022-10-30", .ordinary n, p⟩ : LawSource.Provision)
    [designationRule.provision, adjacentRule.provision, planningRule.provision,
      conditionsRule.provision, referralRule.provision, enforcementRule.provision] =
      [cite 65 "1", cite 65 "1", cite 65 "2", cite 67 "1", cite 89 "1", cite 90 "1"] ∧
    referralRule.supporting.map (·.provision) = [cite 65 "1"] ∧
    enforcementRule.supporting.map (·.provision) = [cite 67 "1", cite 65 "1"] := by decide

/-- 地方已实行非猪定点且确认未经定点，仅改变自食证据。 -/
example (b : Bool) :
    let x : Activity := ⟨.negated, .established, .established, .established,
      .established, .established⟩
    referral b x .negated = .negated ∧
    referral b { x with ownConsumption := .negated } .negated = .established ∧
    referral b { x with ownConsumption := .undetermined } .negated = .undetermined := by
  cases b <;> decide

/-- 农村个人自宰自食与转售相区分。地方制度不明时不径行转致。 -/
example :
    let x : Activity := ⟨.established, .undetermined, .established, .established,
      .established, .established⟩
    referral true x .negated = .negated ∧
    referral true { x with ownConsumption := .negated } .negated = .established ∧
    referral true { x with ownConsumption := .undetermined } .negated = .undetermined ∧
    referral true { x with pig := .negated, rural := .negated } .negated = .undetermined := by
  decide

/-- 同一非猪企业，仅运载工具不合格。复查日期、补正与定点管理各自改变不同输出。 -/
example :
    let good : Inspection := ⟨.established, .established, .established, .established,
      .established, .established, .established, .established⟩
    let bad := { good with vehicles := FactStatus.negated }
    let c : CaseFile := ⟨.established, .established, bad, .established, some 20, 21, bad,
      .negated, .negated⟩
    rectify c = .established ∧ closeOrder { c with reviewDay := 20 } = .negated ∧
    closeOrder c = .established ∧ revocation c = .negated ∧
    revocation { c with localRegime := .established } = .established ∧
    revocation { c with localRegime := .undetermined } = .undetermined ∧
    closeOrder { c with review := good } = .negated ∧
    closeOrder { c with review := { good with vehicles := .undetermined } } = .undetermined ∧
    closeOrder { c with lastDay := none } = .undetermined := by decide

/-! ## 与逐款抽取记录对照。第67条保留引句并逐项恢复印刷项号。 -/

@[legal_model, legal_non_action] inductive Clause where
  | designation | planning | enterpriseConditions
  | water | facilities | technicians | inspectors | documentation
  | undesignatedReferral | stagedEnforcement
  deriving DecidableEq, Repr

@[legal_model] def designationScope : LegalModel (List Clause) :=
  designationRule.withExpected [.designation]

@[legal_model] def designationMap : LegalModel.EnumerationMapping designationScope :=
  designationScope.mapSingleExplicit
    "国家实行生猪定点屠宰制度。对生猪以外的其他畜禽可以实行定点屠宰，具体办法由省、自治区、直辖市制定。农村地区个人自宰自食的除外" [.designation]

@[norm_projection] def designationProjection : LegalModel.EnumerationProjection designationScope :=
  designationMap.statement .procedure "国家"
    (decode := designationMap.decodeExact
      "实行生猪定点屠宰制度；对生猪以外的其他畜禽可以实行定点屠宰，具体办法由省、自治区、直辖市制定"
      "国家实行生猪定点屠宰制度。对生猪以外的其他畜禽可以实行定点屠宰，具体办法由省、自治区、直辖市制定。农村地区个人自宰自食的除外")
    (exceptions := ["农村地区个人自宰自食的除外"])
    (wrongActors := ["县人民政府"])
    (variants := [(fun t => t.replace "可以实行" "必须实行", none)])

@[legal_model] def planningScope : LegalModel (List Clause) :=
  planningRule.withExpected [.planning]

@[legal_model] def planningMap : LegalModel.EnumerationMapping planningScope :=
  planningScope.mapSingleExplicit
    "省、自治区、直辖市人民政府应当按照科学布局、集中屠宰、有利流通、方便群众的原则，结合畜禽养殖、动物疫病防控和畜禽产品消费等实际情况，制定畜禽屠宰行业发展规划并组织实施" [.planning]

@[norm_projection] def planningProjection : LegalModel.EnumerationProjection planningScope :=
  planningMap.statement .duty "省、自治区、直辖市人民政府"
    (decode := planningMap.decodeExact
      "制定畜禽屠宰行业发展规划并组织实施"
      "省、自治区、直辖市人民政府应当按照科学布局、集中屠宰、有利流通、方便群众的原则，结合畜禽养殖、动物疫病防控和畜禽产品消费等实际情况，制定畜禽屠宰行业发展规划并组织实施")
    (prerequisites := ["按照科学布局、集中屠宰、有利流通、方便群众的原则，结合畜禽养殖、动物疫病防控和畜禽产品消费等实际情况"])
    (wrongActors := ["畜禽屠宰企业"])
    (variants := [(fun t => t.replace "并组织实施" "", none)])

@[legal_model] def conditionsScope : LegalModel (List Clause) :=
  conditionsRule.withExpected [.enterpriseConditions, .water, .facilities, .technicians, .inspectors, .documentation]

@[legal_model] def conditionsMap : LegalModel.EnumerationMapping conditionsScope :=
  conditionsScope.mapAtoms [
    ("畜禽屠宰企业应当具备下列条件：", .enterpriseConditions),
    ("（一）有与屠宰规模相适应、水质符合国家规定标准的用水供应条件", .water),
    ("（二）有符合国家规定的设施设备和运载工具", .facilities),
    ("（三）有依法取得健康证明的屠宰技术人员", .technicians),
    ("（四）有经考核合格的兽医卫生检验人员", .inspectors),
    ("（五）依法取得动物防疫条件合格证和其他法律法规规定的证明文件", .documentation)]

@[norm_projection] def conditionsProjection : LegalModel.EnumerationProjection conditionsScope :=
  conditionsMap.statement .duty "畜禽屠宰企业"
    (decode := fun text => do
      let body ← text.dropPrefix? "应当具备下列条件："
      let intro ← conditionsMap.decode "畜禽屠宰企业应当具备下列条件："
      let items ← conditionsMap.decodeParts "；" ["（一）", "（二）", "（三）", "（四）", "（五）"] body.toString
      return intro ++ items)
    (joinPrintedLines := true)
    (wrongActors := ["运输企业"])
    (variants := [(fun t => t.replace "和运载工具" "", none)])

@[legal_model] def referralScope : LegalModel (List Clause) :=
  referralRule.withExpected [.undesignatedReferral]

@[legal_model] def referralMap : LegalModel.EnumerationMapping referralScope :=
  referralScope.mapSingleExplicit
    "违反本法规定，未经定点从事畜禽屠宰活动的，依照有关法律法规的规定处理、处罚" [.undesignatedReferral]

@[norm_projection] def referralProjection : LegalModel.EnumerationProjection referralScope :=
  referralMap.statement .other "未经定点从事畜禽屠宰活动的"
    (decode := referralMap.decodeExact
      "依照有关法律法规的规定处理、处罚"
      "违反本法规定，未经定点从事畜禽屠宰活动的，依照有关法律法规的规定处理、处罚")
    (prerequisites := ["违反本法规定，未经定点从事畜禽屠宰活动"])
    (wrongActors := ["已定点企业"])
    (variants := [(fun t => t.replace "处理、处罚" "直接罚款", none)])

@[legal_model] def enforcementScope : LegalModel (List Clause) :=
  enforcementRule.withExpected [.stagedEnforcement]

@[legal_model] def enforcementMap : LegalModel.EnumerationMapping enforcementScope :=
  enforcementScope.mapSingleExplicit
    "县级以上地方人民政府农业农村主管部门发现畜禽屠宰企业不再具备本法规定条件的，应当责令停业整顿，并限期整改；逾期仍未达到本法规定条件的，责令关闭，对实行定点屠宰管理的，由发证机关依法吊销定点屠宰证书" [.stagedEnforcement]

@[norm_projection] def enforcementProjection : LegalModel.EnumerationProjection enforcementScope :=
  enforcementMap.statement .penalty "县级以上地方人民政府农业农村主管部门"
    (decode := enforcementMap.decodeExact
      "责令停业整顿，并限期整改；逾期仍未达到本法规定条件的，责令关闭，对实行定点屠宰管理的，由发证机关依法吊销定点屠宰证书"
      "县级以上地方人民政府农业农村主管部门发现畜禽屠宰企业不再具备本法规定条件的，应当责令停业整顿，并限期整改；逾期仍未达到本法规定条件的，责令关闭，对实行定点屠宰管理的，由发证机关依法吊销定点屠宰证书")
    (prerequisites := ["发现畜禽屠宰企业不再具备本法规定条件"])
    (proceduralTiming := some "限期整改后逾期仍未达到条件")
    (wrongActors := ["行业协会"])
    (variants := [(fun t => t.replace "逾期仍未达到" "尚未逾期未达到", none)])

end CnLaw.Semantics.Economic.AnimalHusbandry.SlaughterControl
