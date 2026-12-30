import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Procedural.StatutoryPeriods.Fiscal

/-!
# 《中华人民共和国耕地占用税法》第1、9、10、13至16条 · 立法目的、征收管理、部门协作、法律责任与施行废止

2018-12-29 通过（权威版本日 `2018-12-29`），2019-09-01 施行（第16条）。全国库经济法
`cn_05_053`。原文逐字核对 `corpus/national/cn_05_053/articles/` 与仓库固定镜像逐条规范层
（`CnLawNational.N.Economic.S053`）。

本模块补齐《耕地占用税法》其余7条实质语义模型与逐条类型化 `@[norm_projection]` 原文对照：
- 第1条：合理利用土地资源、加强土地管理、保护耕地三项立法目的；
- 第9条：税务机关负责征收耕地占用税的职权与征管归属；
- 第10条：纳税义务发生时间（收到书面通知当日）、三十日内申报缴纳，以及自然资源主管部门凭完税或
  免税凭证与其他有关文件发放建设用地批准书；
- 第13条：涉税信息共享与工作配合机制、相关部门定期提供信息、异常或逾期申报提请复核及收到复核申请
  之日起三十日内出具复核意见（导入并与既有 `StatutoryPeriods.Fiscal.FarmlandTax` 保持期限衔接）；
- 第14条：耕地占用税征收管理同时依照本法与《税收征收管理法》执行；
- 第15条：纳税人、税务机关及其工作人员违反本法规定的法律责任转致；
- 第16条：2019年9月1日起施行并同时废止2007年12月1日国务院公布的《耕地占用税暂行条例》。
-/

namespace CnLaw.Semantics.Economic.FarmlandOccupation.Administration
open CnLaw CnLaw.Organization CnLaw.TimePeriod

/-! ## 第1条：立法目的 -/

/-- 第1条明列的三项立法目的。 -/
@[legal_model, legal_non_action] inductive PurposeObjective where
  | rationalLandResourceUse
  | strengthenLandManagement
  | protectFarmland
  deriving DecidableEq, Repr

@[legal_model] def purposeObjectives : LegalModel (List PurposeObjective) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 1, "1"⟩,
        "为了合理利用土地资源，加强土地管理，保护耕地，制定本法。"⟩
     methods := [.literal]
     conclusion := "第1条明列合理利用土地资源、加强土地管理、保护耕地三项立法目的。"
     scopeNote := "仅绑定立法目的枚举，不创设独立行为义务或罚则。" },
   [.rationalLandResourceUse, .strengthenLandManagement, .protectFarmland]⟩

@[legal_model] def purposeObjectivesMapping :
    LegalModel.EnumerationMapping purposeObjectives :=
  purposeObjectives.mapAtoms [
    ("合理利用土地资源", .rationalLandResourceUse),
    ("加强土地管理", .strengthenLandManagement),
    ("保护耕地", .protectFarmland)]

theorem purposeObjectives_count : purposeObjectives.expected.length = 3 := rfl

/-- 第1条目的射程三态判定：任一立法目的成立即落入本法立法目的射程，三项均否定才否定。 -/
@[legal_model] def legislativePurpose :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 1, "1"⟩,
        "为了合理利用土地资源，加强土地管理，保护耕地，制定本法。"⟩
     methods := [.literal]
     conclusion := "服务于合理利用土地资源、加强土地管理或者保护耕地之一的规则或措施，落入第1条立法目的射程。"
     scopeNote := "仅作目的解释与体系定位，不单独产生纳税义务或法律责任。"
     externalFacts := ["是否服务于合理利用土地资源", "是否服务于加强土地管理", "是否服务于保护耕地"] },
   fun rationalUse landMgmt protectLand =>
     (rationalUse.or landMgmt).or protectLand⟩

theorem legislativePurpose_established_iff (a b c : FactStatus) :
    legislativePurpose.expected a b c = .established ↔
      a = .established ∨ b = .established ∨ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem legislativePurpose_negated_iff (a b c : FactStatus) :
    legislativePurpose.expected a b c = .negated ↔
      a = .negated ∧ b = .negated ∧ c = .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem legislativePurpose_undetermined_iff (a b c : FactStatus) :
    legislativePurpose.expected a b c = .undetermined ↔
      ¬(a = .established ∨ b = .established ∨ c = .established) ∧
      ¬(a = .negated ∧ b = .negated ∧ c = .negated) := by
  cases a <;> cases b <;> cases c <;> decide

/-! ## 第9条：征收机关 -/

/-- 第9条：耕地占用税由税务机关负责征收的职权归属核验。 -/
@[legal_model] def collectionCompetence :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 9, "1"⟩,
        "耕地占用税由税务机关负责征收。"⟩
     methods := [.literal]
     conclusion := "仅当征收对象为耕地占用税且征收主体为税务机关时，具备第9条法定征收职权。"
     scopeNote := "仅判定主体职权归属；具体征管程序及地域管辖另依本法与《税收征收管理法》核定。"
     externalFacts := ["征收主体是否为税务机关", "征收事项是否为耕地占用税"] },
   fun isTaxAuthority isFarmlandTax => isTaxAuthority.and isFarmlandTax⟩

theorem collectionCompetence_established_iff (a b : FactStatus) :
    collectionCompetence.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem collectionCompetence_negated_iff (a b : FactStatus) :
    collectionCompetence.expected a b = .negated ↔
      a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

theorem collectionCompetence_undetermined_iff (a b : FactStatus) :
    collectionCompetence.expected a b = .undetermined ↔
      ¬(a = .established ∧ b = .established) ∧ ¬(a = .negated ∨ b = .negated) := by
  cases a <;> cases b <;> decide

/-! ## 第10条：纳税义务发生时间、三十日申报缴纳与批准书发放凭据 -/

/-- 第10条第1款：纳税义务发生与三十日内申报缴纳核验结果。 -/
@[legal_model] structure DeclarationTimelinessOutcome where
  /-- 纳税义务是否已在收到书面通知当日发生 -/
  liabilityArisen : FactStatus
  /-- 申报缴纳是否在自纳税义务发生之日起三十日内完成 -/
  timelyDeclaredAndPaid : FactStatus
  deriving DecidableEq

/-- 第10条第1款：纳税人收到自然资源主管部门办理占用耕地手续书面通知当日发生纳税义务，
并应自纳税义务发生之日起三十日内申报缴纳耕地占用税。
日期按公历有效 `Ymd` 校验并比较序数日差（含起算日与第30日）；日期缺失或非法返回未定。 -/
@[legal_model] def declarationTimeliness :
    LegalModel (FactStatus → Option Ymd → Option Ymd → DeclarationTimelinessOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 10, "1"⟩,
        "耕地占用税的纳税义务发生时间为纳税人收到自然资源主管部门办理占用耕地手续的书面通知的当日。纳税人应当自纳税义务发生之日起三十日内申报缴纳耕地占用税。"⟩
     methods := [.literal]
     conclusion := "收到自然资源主管部门办理占用耕地手续的书面通知且通知日期有效时纳税义务发生；申报缴纳日在通知收到日至其后三十日（含两端）内为按期申报缴纳。"
     scopeNote := "三十日按公历自然日计算（不自动顺延节假日）；收到通知事实及实际申报缴纳日期由外部核定，日期非法或缺失时保持未定。"
     externalFacts := ["是否收到自然资源主管部门办理占用耕地手续的书面通知",
       "收到书面通知的日期", "申报缴纳耕地占用税的日期"] },
   fun receivedWrittenNotice noticeDate paidDate =>
     let noticeDateStatus : FactStatus :=
       match noticeDate with
       | some n => if n.valid then .established else .undetermined
       | none => .undetermined
     let arisen := receivedWrittenNotice.and noticeDateStatus
     let windowStatus : FactStatus :=
       match noticeDate, paidDate with
       | some n, some p =>
         if n.valid && p.valid then
           if n.toOrdinal ≤ p.toOrdinal && p.toOrdinal ≤ n.toOrdinal + 30 then
             .established
           else .negated
         else .undetermined
       | _, _ => .undetermined
     { liabilityArisen := arisen
       timelyDeclaredAndPaid := arisen.and windowStatus }⟩

theorem declarationTimeliness_arisen_iff (r : FactStatus) (n : Ymd) (p : Option Ymd)
    (hn : n.valid = true) :
    (declarationTimeliness.expected r (some n) p).liabilityArisen = .established ↔
      r = .established := by
  simp only [declarationTimeliness, hn, ite_true]
  cases r <;> decide

theorem declarationTimeliness_timely_iff (r : FactStatus) (n p : Ymd)
    (hn : n.valid = true) (hp : p.valid = true) :
    (declarationTimeliness.expected r (some n) (some p)).timelyDeclaredAndPaid = .established ↔
      r = .established ∧ n.toOrdinal ≤ p.toOrdinal ∧ p.toOrdinal ≤ n.toOrdinal + 30 := by
  by_cases hwin : n.toOrdinal ≤ p.toOrdinal ∧ p.toOrdinal ≤ n.toOrdinal + 30
  · have hb : (decide (n.toOrdinal ≤ p.toOrdinal) && decide (p.toOrdinal ≤ n.toOrdinal + 30)) = true := by
      simp [hwin.1, hwin.2]
    simp only [declarationTimeliness, hn, hp, Bool.and_self, ite_true, hb]
    cases r <;> simp [FactStatus.and, hwin.1, hwin.2]
  · have hb : (decide (n.toOrdinal ≤ p.toOrdinal) && decide (p.toOrdinal ≤ n.toOrdinal + 30)) = false := by
      cases h1 : decide (n.toOrdinal ≤ p.toOrdinal) <;> cases h2 : decide (p.toOrdinal ≤ n.toOrdinal + 30)
      · rfl
      · rfl
      · rfl
      · exfalso
        exact hwin ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
    simp only [declarationTimeliness, hn, hp, Bool.and_self, ite_true, hb, Bool.false_eq_true, ite_false]
    cases r <;> simp [FactStatus.and, hwin]

theorem declarationTimeliness_late_negated (n p : Ymd)
    (hn : n.valid = true) (hp : p.valid = true) (hlate : n.toOrdinal + 30 < p.toOrdinal) :
    (declarationTimeliness.expected .established (some n) (some p)).timelyDeclaredAndPaid = .negated := by
  have hnotle : ¬ (p.toOrdinal ≤ n.toOrdinal + 30) := Nat.not_le_of_gt hlate
  simp [declarationTimeliness, hn, hp, hnotle, FactStatus.and]

theorem declarationTimeliness_invalid_date_undetermined (n p : Ymd)
    (hinvalid : n.valid = false ∨ p.valid = false) :
    (declarationTimeliness.expected .established (some n) (some p)).timelyDeclaredAndPaid = .undetermined := by
  cases hinvalid with
  | inl h => simp [declarationTimeliness, h, FactStatus.and]
  | inr h =>
    cases hv : n.valid <;> simp [declarationTimeliness, h, hv, FactStatus.and]

theorem declarationTimeliness_missing_paid_date_undetermined (n : Ymd) (hn : n.valid = true) :
    declarationTimeliness.expected .established (some n) none =
      { liabilityArisen := .established, timelyDeclaredAndPaid := .undetermined } := by
  simp [declarationTimeliness, hn, FactStatus.and]

/-- 第10条第2款：自然资源主管部门凭耕地占用税完税凭证或者免税凭证和其他有关文件
发放建设用地批准书的凭据核验。 -/
@[legal_model] def approvalCertificateIssuance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 10, "2"⟩,
        "自然资源主管部门凭耕地占用税完税凭证或者免税凭证和其他有关文件发放建设用地批准书。"⟩
     methods := [.literal]
     conclusion := "发放建设用地批准书须同时具备耕地占用税完税凭证或免税凭证之一，以及法定其他有关文件。"
     scopeNote := "仅判定发放建设用地批准书的法定凭据条件，不替代用地审批本身的实质审查。"
     externalFacts := ["是否具备耕地占用税完税凭证", "是否具备耕地占用税免税凭证",
       "是否具备其他有关文件"] },
   fun taxPaidVoucher taxExemptVoucher otherRequiredDocs =>
     (taxPaidVoucher.or taxExemptVoucher).and otherRequiredDocs⟩

theorem approvalCertificateIssuance_established_iff (a b c : FactStatus) :
    approvalCertificateIssuance.expected a b c = .established ↔
      (a = .established ∨ b = .established) ∧ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem approvalCertificateIssuance_negated_iff (a b c : FactStatus) :
    approvalCertificateIssuance.expected a b c = .negated ↔
      (a = .negated ∧ b = .negated) ∨ c = .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem approvalCertificateIssuance_undetermined_propagates :
    approvalCertificateIssuance.expected .established .negated .undetermined = .undetermined ∧
    approvalCertificateIssuance.expected .undetermined .negated .established = .undetermined ∧
    approvalCertificateIssuance.expected .negated .undetermined .established = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 第13条：涉税信息共享、部门协助与三十日复核机制 -/

/-- 第13条第1款明列的定期提供农用地转用、临时占地等信息的协助部门类别（开放列举“等相关部门”）。 -/
@[legal_model, legal_non_action] inductive CooperatingDepartment where
  | naturalResources
  | agricultureAndRuralAffairs
  | waterResources
  | otherRelevantDepartment
  deriving DecidableEq, Repr

@[legal_model] def cooperatingDepartments : LegalModel (List CooperatingDepartment) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 13, "1"⟩,
        "县级以上地方人民政府自然资源、农业农村、水利等相关部门应当定期向税务机关提供农用地转用、临时占地等信息，协助税务机关加强耕地占用税征收管理。"⟩
     methods := [.literal]
     conclusion := "县级以上地方人民政府自然资源、农业农村、水利以及其他相关部门负有定期提供信息与协助征管义务。"
     scopeNote := "“等相关部门”作为开放兜底保留，具体机关归属由外部事实核定。" },
   [.naturalResources, .agricultureAndRuralAffairs, .waterResources, .otherRelevantDepartment]⟩

@[legal_model] def cooperatingDepartmentsMapping :
    LegalModel.EnumerationMapping cooperatingDepartments :=
  cooperatingDepartments.mapAtoms [
    ("自然资源", .naturalResources),
    ("农业农村", .agricultureAndRuralAffairs),
    ("水利", .waterResources),
    ("等相关部门", .otherRelevantDepartment)]

theorem cooperatingDepartments_count : cooperatingDepartments.expected.length = 4 := rfl

/-- 第13条第1款：税务机关与相关部门信息共享、工作配合及定期供数核验结果。 -/
@[legal_model] structure InterDepartmentalCooperationOutcome where
  /-- 税务机关是否已与相关部门建立涉税信息共享机制和工作配合机制 -/
  taxAuthorityMechanismsReady : FactStatus
  /-- 县级以上地方相关部门是否已定期提供农用地转用、临时占地等信息协助征管 -/
  departmentAssistanceReady : FactStatus
  /-- 第13条第1款两项日常协作义务是否全部齐备 -/
  fullCooperationReady : FactStatus
  deriving DecidableEq

@[legal_model] def interDepartmentalCooperation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      InterDepartmentalCooperationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 13, "1"⟩,
        "税务机关应当与相关部门建立耕地占用税涉税信息共享机制和工作配合机制。县级以上地方人民政府自然资源、农业农村、水利等相关部门应当定期向税务机关提供农用地转用、临时占地等信息，协助税务机关加强耕地占用税征收管理。"⟩
     methods := [.literal]
     conclusion := "税务机关应同时建立涉税信息共享机制与工作配合机制；县级以上地方人民政府相关部门应定期提供涉税信息协助征管；两者均成立时日常协作齐备。"
     scopeNote := "分别核验税务机关建制义务与地方相关部门定期供数义务；“定期”的具体周期由地方配套办法确定。"
     externalFacts := ["是否建立涉税信息共享机制", "是否建立工作配合机制",
       "是否属于县级以上地方人民政府相关部门", "是否定期提供农用地转用、临时占地等信息协助征管"] },
   fun infoSharing workCoordination countyOrAboveDept regularDataSupply =>
     let mech := infoSharing.and workCoordination
     let assist := countyOrAboveDept.and regularDataSupply
     { taxAuthorityMechanismsReady := mech
       departmentAssistanceReady := assist
       fullCooperationReady := mech.and assist }⟩

theorem interDepartmentalCooperation_mechanisms_iff (a b c d : FactStatus) :
    (interDepartmentalCooperation.expected a b c d).taxAuthorityMechanismsReady = .established ↔
      a = .established ∧ b = .established := by
  simp only [interDepartmentalCooperation]
  cases a <;> cases b <;> decide

theorem interDepartmentalCooperation_assistance_iff (a b c d : FactStatus) :
    (interDepartmentalCooperation.expected a b c d).departmentAssistanceReady = .established ↔
      c = .established ∧ d = .established := by
  simp only [interDepartmentalCooperation]
  cases c <;> cases d <;> decide

theorem interDepartmentalCooperation_full_iff (a b c d : FactStatus) :
    (interDepartmentalCooperation.expected a b c d).fullCooperationReady = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧ d = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem interDepartmentalCooperation_full_negated_iff (a b c d : FactStatus) :
    (interDepartmentalCooperation.expected a b c d).fullCooperationReady = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated ∨ d = .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- 第13条第2款：提请复核权与三十日内出具复核意见核验结果。 -/
@[legal_model] structure TaxReviewReferralOutcome where
  /-- 税务机关是否具备提请相关部门复核的法定事由 -/
  mayRequestReview : FactStatus
  /-- 相关部门是否在收到税务机关复核申请之日起三十日内出具复核意见 -/
  opinionTimely : FactStatus
  deriving DecidableEq

/-- 第13条第2款：发现申报数据资料异常或未按规定期限申报纳税时，税务机关可提请复核；
相关部门应自收到税务机关复核申请之日起三十日内出具复核意见。 -/
@[legal_model] def taxReviewReferral :
    LegalModel (FactStatus → FactStatus → Option Ymd → Option Ymd → TaxReviewReferralOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 13, "2"⟩,
        "税务机关发现纳税人的纳税申报数据资料异常或者纳税人未按照规定期限申报纳税的，可以提请相关部门进行复核，相关部门应当自收到税务机关复核申请之日起三十日内向税务机关出具复核意见。"⟩
     methods := [.literal]
     conclusion := "申报数据资料异常或者未按规定期限申报纳税任一成立时，税务机关可以提请复核；相关部门在收到复核申请日至其后三十日（含两端）内出具复核意见为按期履行。"
     scopeNote := "提请复核事由与三十日复核期限分别核验，互不替代；收到复核申请日或出具意见日缺失/非法时，期限判定保持未定。"
     externalFacts := ["是否发现纳税申报数据资料异常", "纳税人是否未按规定期限申报纳税",
       "相关部门收到税务机关复核申请的日期", "相关部门向税务机关出具复核意见的日期"] },
   fun dataAnomaly missedDeadline requestReceived opinionIssued =>
     let mayRefer := dataAnomaly.or missedDeadline
     let timely : FactStatus :=
       match requestReceived, opinionIssued with
       | some r, some o =>
         if r.valid && o.valid then
           if r.toOrdinal ≤ o.toOrdinal && o.toOrdinal ≤ r.toOrdinal + 30 then
             .established
           else .negated
         else .undetermined
       | _, _ => .undetermined
     { mayRequestReview := mayRefer
       opinionTimely := timely }⟩

theorem taxReviewReferral_mayRequest_iff (a m : FactStatus) (r o : Option Ymd) :
    (taxReviewReferral.expected a m r o).mayRequestReview = .established ↔
      a = .established ∨ m = .established := by
  simp only [taxReviewReferral]
  cases a <;> cases m <;> decide

theorem taxReviewReferral_mayRequest_negated_iff (a m : FactStatus) (r o : Option Ymd) :
    (taxReviewReferral.expected a m r o).mayRequestReview = .negated ↔
      a = .negated ∧ m = .negated := by
  simp only [taxReviewReferral]
  cases a <;> cases m <;> decide

theorem taxReviewReferral_opinionTimely_iff (a m : FactStatus) (r o : Ymd)
    (hr : r.valid = true) (ho : o.valid = true) :
    (taxReviewReferral.expected a m (some r) (some o)).opinionTimely = .established ↔
      r.toOrdinal ≤ o.toOrdinal ∧ o.toOrdinal ≤ r.toOrdinal + 30 := by
  by_cases hwin : r.toOrdinal ≤ o.toOrdinal ∧ o.toOrdinal ≤ r.toOrdinal + 30
  · simp [taxReviewReferral, hr, ho, hwin.1, hwin.2]
  · simp [taxReviewReferral, hr, ho, hwin]

/-- 与既有 `StatutoryPeriods.Fiscal.FarmlandTax.reviewTimely` 在有效公历序数日上的等价衔接。 -/
theorem taxReviewReferral_matches_fiscal_window (a m : FactStatus) (r o : Ymd)
    (hr : r.valid = true) (ho : o.valid = true) :
    (taxReviewReferral.expected a m (some r) (some o)).opinionTimely = .established ↔
      CnLaw.Semantics.StatutoryPeriods.FarmlandTax.reviewTimely r.toOrdinal o.toOrdinal = true := by
  rw [taxReviewReferral_opinionTimely_iff a m r o hr ho]
  simp [CnLaw.Semantics.StatutoryPeriods.FarmlandTax.reviewTimely,
    CnLaw.Semantics.StatutoryPeriods.within]

theorem taxReviewReferral_late_negated (a m : FactStatus) (r o : Ymd)
    (hr : r.valid = true) (ho : o.valid = true) (hlate : r.toOrdinal + 30 < o.toOrdinal) :
    (taxReviewReferral.expected a m (some r) (some o)).opinionTimely = .negated := by
  have hnotle : ¬ (o.toOrdinal ≤ r.toOrdinal + 30) := Nat.not_le_of_gt hlate
  simp [taxReviewReferral, hr, ho, hnotle]

theorem taxReviewReferral_invalid_date_undetermined (a m : FactStatus) (r o : Ymd)
    (hinvalid : r.valid = false ∨ o.valid = false) :
    (taxReviewReferral.expected a m (some r) (some o)).opinionTimely = .undetermined := by
  cases hinvalid with
  | inl h => simp [taxReviewReferral, h]
  | inr h => simp [taxReviewReferral, h]

/-! ## 第14条：征收管理法律衔接 -/

/-- 第14条：耕地占用税征收管理依照本法和《中华人民共和国税收征收管理法》执行。 -/
@[legal_model] def collectionGovernance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 14, "1"⟩,
        "耕地占用税的征收管理，依照本法和《中华人民共和国税收征收管理法》的规定执行。"⟩
     methods := [.literal]
     conclusion := "耕地占用税征收管理行为同时符合本法与《中华人民共和国税收征收管理法》规定时为合法执行；任一依据不满足即不成立。"
     scopeNote := "仅建模第14条双法衔接结构，具体征管措施要件以本法及《税收征收管理法》相应条款为准。"
     externalFacts := ["是否属于耕地占用税征收管理事项", "是否符合本法规定",
       "是否符合《中华人民共和国税收征收管理法》规定"] },
   fun isAdminMatter compliesWithThisLaw compliesWithTaxAdminLaw =>
     isAdminMatter.and (compliesWithThisLaw.and compliesWithTaxAdminLaw)⟩

theorem collectionGovernance_established_iff (a b c : FactStatus) :
    collectionGovernance.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem collectionGovernance_negated_iff (a b c : FactStatus) :
    collectionGovernance.expected a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem collectionGovernance_undetermined_iff (a b c : FactStatus) :
    collectionGovernance.expected a b c = .undetermined ↔
      ¬(a = .established ∧ b = .established ∧ c = .established) ∧
      ¬(a = .negated ∨ b = .negated ∨ c = .negated) := by
  cases a <;> cases b <;> cases c <;> decide

/-! ## 第15条：法律责任转致 -/

/-- 第15条明列的三类追责主体。 -/
@[legal_model, legal_non_action] inductive LiableActorKind where
  | taxpayer
  | taxAuthority
  | taxAuthorityStaff
  deriving DecidableEq, Repr

@[legal_model] def liableActorKinds : LegalModel (List LiableActorKind) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 15, "1"⟩,
        "纳税人、税务机关及其工作人员违反本法规定的，依照《中华人民共和国税收征收管理法》和有关法律法规的规定追究法律责任。"⟩
     methods := [.literal]
     conclusion := "第15条追责主体包括纳税人、税务机关及其工作人员三类。"
     scopeNote := "仅绑定主体范围，具体违法形态与责任幅度转致《税收征收管理法》和有关法律法规。" },
   [.taxpayer, .taxAuthority, .taxAuthorityStaff]⟩

@[legal_model] def liableActorKindsMapping :
    LegalModel.EnumerationMapping liableActorKinds :=
  liableActorKinds.mapAtoms [
    ("纳税人", .taxpayer),
    ("税务机关", .taxAuthority),
    ("工作人员", .taxAuthorityStaff)]

theorem liableActorKinds_count : liableActorKinds.expected.length = 3 := rfl

/-- 第15条：违反本法规定追究法律责任的触发门控。 -/
@[legal_model] def legalLiabilityTriggered :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 15, "1"⟩,
        "纳税人、税务机关及其工作人员违反本法规定的，依照《中华人民共和国税收征收管理法》和有关法律法规的规定追究法律责任。"⟩
     methods := [.literal]
     conclusion := "属于纳税人、税务机关或其工作人员且违反本法规定的，触发依《税收征收管理法》及有关法律法规追究法律责任。"
     scopeNote := "仅判定第15条追责转致条件，不直接计算具体罚款或处分档次。"
     externalFacts := ["行为主体是否属于纳税人、税务机关或其工作人员", "是否违反本法规定"] },
   fun coveredActor violatedThisLaw => coveredActor.and violatedThisLaw⟩

theorem legalLiabilityTriggered_established_iff (a b : FactStatus) :
    legalLiabilityTriggered.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem legalLiabilityTriggered_negated_iff (a b : FactStatus) :
    legalLiabilityTriggered.expected a b = .negated ↔
      a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

theorem legalLiabilityTriggered_undetermined_iff (a b : FactStatus) :
    legalLiabilityTriggered.expected a b = .undetermined ↔
      ¬(a = .established ∧ b = .established) ∧ ¬(a = .negated ∨ b = .negated) := by
  cases a <;> cases b <;> decide

/-! ## 第16条：施行日期与旧暂行条例同时废止 -/

/-- 第16条：本法施行与2007年《耕地占用税暂行条例》废止的时点状态。 -/
@[legal_model] structure RegimeTransitionOutcome where
  /-- 本法在该公历日是否已施行 -/
  lawInForce : FactStatus
  /-- 2007年12月1日国务院公布的《中华人民共和国耕地占用税暂行条例》在该日是否已同时废止 -/
  interimRegulationRepealed : FactStatus
  deriving DecidableEq

/-- 第16条：以 2019-09-01 为界判定本法施行与2007年暂行条例同时废止状态；
日期缺失或非有效公历日时保持未定。 -/
@[legal_model] def regimeAtDate :
    LegalModel (Option Ymd → RegimeTransitionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 16, "1"⟩,
        "本法自2019年9月1日起施行。2007年12月1日国务院公布的《中华人民共和国耕地占用税暂行条例》同时废止。"⟩
     methods := [.literal]
     conclusion := "自2019年9月1日（含当日）起本法施行且2007年暂行条例同时废止；2019年8月31日及之前本法尚未施行且旧暂行条例未依本条废止。"
     scopeNote := "仅判定文本施行与废止时间节点；跨期占用行为的个案溯及力或过渡适用另依《立法法》与配套公告核定。"
     externalFacts := ["待核验的公历日期"] },
   fun day? =>
     match day? with
     | none => { lawInForce := .undetermined, interimRegulationRepealed := .undetermined }
     | some d =>
       if d.valid then
         if (Ymd.mk 2019 9 1).le d then
           { lawInForce := .established, interimRegulationRepealed := .established }
         else
           { lawInForce := .negated, interimRegulationRepealed := .negated }
       else
         { lawInForce := .undetermined, interimRegulationRepealed := .undetermined }⟩

theorem regimeAtDate_in_force_iff (d : Ymd) (hd : d.valid = true) :
    (regimeAtDate.expected (some d)).lawInForce = .established ↔
      (Ymd.mk 2019 9 1).le d = true := by
  by_cases h : (Ymd.mk 2019 9 1).le d = true <;> simp [regimeAtDate, hd, h]

theorem regimeAtDate_simultaneous_repeal (day? : Option Ymd) :
    (regimeAtDate.expected day?).lawInForce =
      (regimeAtDate.expected day?).interimRegulationRepealed := by
  cases day? with
  | none => rfl
  | some d =>
    cases hv : d.valid <;> cases hle : (Ymd.mk 2019 9 1).le d <;> simp [regimeAtDate, hv, hle]

theorem regimeAtDate_boundary_days :
    regimeAtDate.expected (some ⟨2019, 8, 31⟩) =
      { lawInForce := .negated, interimRegulationRepealed := .negated } ∧
    regimeAtDate.expected (some ⟨2019, 9, 1⟩) =
      { lawInForce := .established, interimRegulationRepealed := .established } := by
  decide

theorem regimeAtDate_invalid_or_missing_undetermined (d : Ymd) (hinv : d.valid = false) :
    regimeAtDate.expected none =
      { lawInForce := .undetermined, interimRegulationRepealed := .undetermined } ∧
    regimeAtDate.expected (some d) =
      { lawInForce := .undetermined, interimRegulationRepealed := .undetermined } := by
  simp [regimeAtDate, hinv]

/-! ## 逐条机器核验投影（第1、9、10、13、14、15、16条） -/

/-- 本模块逐条 NormVerify 规范条款标识。 -/
@[legal_model, legal_non_action] inductive AdministrationNormClause where
  | art1p1LegislativePurpose
  | art9p1TaxAuthorityCollection
  | art10p1LiabilityAndFilingDeadline
  | art10p2ApprovalCertificateVouchers
  | art13p1InfoSharingMechanism
  | art13p1DepartmentDataSupply
  | art13p2TaxReviewReferral
  | art13p2ReviewOpinionDeadline
  | art14p1CollectionGovernanceLink
  | art15p1LegalLiabilityLink
  | art16p1EffectiveDate
  | art16p1RepealInterimReg
  | art16p1InterimPromulgationMeta
  deriving DecidableEq, Repr

@[legal_model] def art1p1Model : LegalModel (List AdministrationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 1) "1"
    "为了合理利用土地资源，加强土地管理，保护耕地，制定本法。").literalModel
    "为合理利用土地资源、加强土地管理、保护耕地制定本法。"
    "仅核对第1条第1款。"
    [.art1p1LegislativePurpose]

@[legal_model] def art1p1Mapping : LegalModel.EnumerationMapping art1p1Model :=
  art1p1Model.mapSingleExplicit
    "为了合理利用土地资源，加强土地管理，保护耕地，制定本法。"
    [.art1p1LegislativePurpose]

@[norm_projection] def art1p1Projection : LegalModel.EnumerationProjection art1p1Model :=
  art1p1Mapping.statement .purpose "本法"
    (decode := art1p1Mapping.decodeExact
      "为了合理利用土地资源，加强土地管理，保护耕地而制定"
      "为了合理利用土地资源，加强土地管理，保护耕地，制定本法。")

@[legal_model] def art9p1Model : LegalModel (List AdministrationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 9) "1"
    "耕地占用税由税务机关负责征收。").literalModel
    "耕地占用税由税务机关负责征收。"
    "上游 N 记录将强制职责表述“负责征收”标为 `.power`，存在模态偏差提示，仅保留原文逐字映射而不强行建立投影。"
    [.art9p1TaxAuthorityCollection]

@[legal_model] def art9p1Mapping : LegalModel.EnumerationMapping art9p1Model :=
  art9p1Model.mapSingleExplicit
    "耕地占用税由税务机关负责征收。"
    [.art9p1TaxAuthorityCollection]

@[legal_model] def art10p1Model : LegalModel (List AdministrationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 10) "1"
    "耕地占用税的纳税义务发生时间为纳税人收到自然资源主管部门办理占用耕地手续的书面通知的当日。纳税人应当自纳税义务发生之日起三十日内申报缴纳耕地占用税。").literalModel
    "收到书面通知当日发生纳税义务，自该日起三十日内申报缴纳。"
    "仅核对第10条第1款。"
    [.art10p1LiabilityAndFilingDeadline]

@[legal_model] def art10p1Mapping : LegalModel.EnumerationMapping art10p1Model :=
  art10p1Model.mapSingleExplicit
    "耕地占用税的纳税义务发生时间为纳税人收到自然资源主管部门办理占用耕地手续的书面通知的当日。纳税人应当自纳税义务发生之日起三十日内申报缴纳耕地占用税。"
    [.art10p1LiabilityAndFilingDeadline]

@[norm_projection] def art10p1Projection : LegalModel.EnumerationProjection art10p1Model :=
  art10p1Mapping.statement .procedure "纳税人"
    (decode := art10p1Mapping.decodeExact
      "纳税义务发生时间为收到自然资源主管部门办理占用耕地手续的书面通知的当日；应当自纳税义务发生之日起三十日内申报缴纳耕地占用税"
      "耕地占用税的纳税义务发生时间为纳税人收到自然资源主管部门办理占用耕地手续的书面通知的当日。纳税人应当自纳税义务发生之日起三十日内申报缴纳耕地占用税。")
    (proceduralTiming := some "收到书面通知的当日；自纳税义务发生之日起三十日内")

@[legal_model] def art10p2Model : LegalModel (List AdministrationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 10) "2"
    "自然资源主管部门凭耕地占用税完税凭证或者免税凭证和其他有关文件发放建设用地批准书。").literalModel
    "自然资源主管部门凭完税凭证或免税凭证和其他有关文件发放建设用地批准书。"
    "仅核对第10条第2款。"
    [.art10p2ApprovalCertificateVouchers]

@[legal_model] def art10p2Mapping : LegalModel.EnumerationMapping art10p2Model :=
  art10p2Model.mapSingleExplicit
    "自然资源主管部门凭耕地占用税完税凭证或者免税凭证和其他有关文件发放建设用地批准书。"
    [.art10p2ApprovalCertificateVouchers]

@[norm_projection] def art10p2Projection : LegalModel.EnumerationProjection art10p2Model :=
  art10p2Mapping.statement .procedure "自然资源主管部门"
    (decode := art10p2Mapping.decodeExact
      "凭耕地占用税完税凭证或者免税凭证和其他有关文件发放建设用地批准书"
      "自然资源主管部门凭耕地占用税完税凭证或者免税凭证和其他有关文件发放建设用地批准书。")

@[legal_model] def art13p1MechanismModel : LegalModel (List AdministrationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 13) "1"
    "税务机关应当与相关部门建立耕地占用税涉税信息共享机制和工作配合机制。").literalModel
    "税务机关应当与相关部门建立涉税信息共享机制和工作配合机制。"
    "仅核对第13条第1款第1句。"
    [.art13p1InfoSharingMechanism]

@[legal_model] def art13p1MechanismMapping :
    LegalModel.EnumerationMapping art13p1MechanismModel :=
  art13p1MechanismModel.mapSingleExplicit
    "税务机关应当与相关部门建立耕地占用税涉税信息共享机制和工作配合机制。"
    [.art13p1InfoSharingMechanism]

@[norm_projection] def art13p1MechanismProjection :
    LegalModel.EnumerationProjection art13p1MechanismModel :=
  art13p1MechanismMapping.statement .duty "税务机关"
    (decode := art13p1MechanismMapping.decodeExact
      "与相关部门建立耕地占用税涉税信息共享机制和工作配合机制"
      "税务机关应当与相关部门建立耕地占用税涉税信息共享机制和工作配合机制。")

@[legal_model] def art13p1DataSupplyModel : LegalModel (List AdministrationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 13) "1"
    "县级以上地方人民政府自然资源、农业农村、水利等相关部门应当定期向税务机关提供农用地转用、临时占地等信息，协助税务机关加强耕地占用税征收管理。").literalModel
    "县级以上地方相关部门应当定期提供农用地转用、临时占地等信息协助征管。"
    "仅核对第13条第1款第2句。"
    [.art13p1DepartmentDataSupply]

@[legal_model] def art13p1DataSupplyMapping :
    LegalModel.EnumerationMapping art13p1DataSupplyModel :=
  art13p1DataSupplyModel.mapSingleExplicit
    "县级以上地方人民政府自然资源、农业农村、水利等相关部门应当定期向税务机关提供农用地转用、临时占地等信息，协助税务机关加强耕地占用税征收管理。"
    [.art13p1DepartmentDataSupply]

@[norm_projection] def art13p1DataSupplyProjection :
    LegalModel.EnumerationProjection art13p1DataSupplyModel :=
  art13p1DataSupplyMapping.statement .duty
    "县级以上地方人民政府自然资源、农业农村、水利等相关部门"
    (decode := art13p1DataSupplyMapping.decodeExact
      "定期向税务机关提供农用地转用、临时占地等信息，协助税务机关加强耕地占用税征收管理"
      "县级以上地方人民政府自然资源、农业农村、水利等相关部门应当定期向税务机关提供农用地转用、临时占地等信息，协助税务机关加强耕地占用税征收管理。")
    (proceduralTiming := some "定期")

@[legal_model] def art13p2ReferralModel : LegalModel (List AdministrationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 13) "2"
    "税务机关发现纳税人的纳税申报数据资料异常或者纳税人未按照规定期限申报纳税的，可以提请相关部门进行复核").literalModel
    "申报数据资料异常或者未按规定期限申报纳税时，税务机关可以提请相关部门复核。"
    "仅核对第13条第2款前段。"
    [.art13p2TaxReviewReferral]

@[legal_model] def art13p2ReferralMapping :
    LegalModel.EnumerationMapping art13p2ReferralModel :=
  art13p2ReferralModel.mapSingleExplicit
    "税务机关发现纳税人的纳税申报数据资料异常或者纳税人未按照规定期限申报纳税的，可以提请相关部门进行复核"
    [.art13p2TaxReviewReferral]

@[norm_projection] def art13p2ReferralProjection :
    LegalModel.EnumerationProjection art13p2ReferralModel :=
  art13p2ReferralMapping.statement .authority "税务机关"
    (decode := art13p2ReferralMapping.decodeExact
      "提请相关部门进行复核"
      "税务机关发现纳税人的纳税申报数据资料异常或者纳税人未按照规定期限申报纳税的，可以提请相关部门进行复核")
    (prerequisites := ["发现纳税人的纳税申报数据资料异常或者纳税人未按照规定期限申报纳税"])

@[legal_model] def art13p2OpinionModel : LegalModel (List AdministrationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 13) "2"
    "相关部门应当自收到税务机关复核申请之日起三十日内向税务机关出具复核意见。").literalModel
    "相关部门应当自收到复核申请之日起三十日内出具复核意见。"
    "仅核对第13条第2款后段。"
    [.art13p2ReviewOpinionDeadline]

@[legal_model] def art13p2OpinionMapping :
    LegalModel.EnumerationMapping art13p2OpinionModel :=
  art13p2OpinionModel.mapSingleExplicit
    "相关部门应当自收到税务机关复核申请之日起三十日内向税务机关出具复核意见。"
    [.art13p2ReviewOpinionDeadline]

@[norm_projection] def art13p2OpinionProjection :
    LegalModel.EnumerationProjection art13p2OpinionModel :=
  art13p2OpinionMapping.statement .duty "相关部门"
    (decode := art13p2OpinionMapping.decodeExact
      "自收到税务机关复核申请之日起三十日内向税务机关出具复核意见"
      "相关部门应当自收到税务机关复核申请之日起三十日内向税务机关出具复核意见。")
    (prerequisites := ["收到税务机关复核申请"])
    (proceduralTiming := some "自收到税务机关复核申请之日起三十日内")
    (quantityConstraint := some "三十日")

@[legal_model] def art14p1Model : LegalModel (List AdministrationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 14) "1"
    "耕地占用税的征收管理，依照本法和《中华人民共和国税收征收管理法》的规定执行。").literalModel
    "耕地占用税征收管理依照本法和《税收征收管理法》执行。"
    "仅核对第14条第1款。"
    [.art14p1CollectionGovernanceLink]

@[legal_model] def art14p1Mapping : LegalModel.EnumerationMapping art14p1Model :=
  art14p1Model.mapSingleExplicit
    "耕地占用税的征收管理，依照本法和《中华人民共和国税收征收管理法》的规定执行。"
    [.art14p1CollectionGovernanceLink]

@[norm_projection] def art14p1Projection : LegalModel.EnumerationProjection art14p1Model :=
  art14p1Mapping.statement .other "耕地占用税征收管理"
    (decode := art14p1Mapping.decodeExact
      "依照本法和《中华人民共和国税收征收管理法》的规定执行"
      "耕地占用税的征收管理，依照本法和《中华人民共和国税收征收管理法》的规定执行。")

@[legal_model] def art15p1Model : LegalModel (List AdministrationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 15) "1"
    "纳税人、税务机关及其工作人员违反本法规定的，依照《中华人民共和国税收征收管理法》和有关法律法规的规定追究法律责任。").literalModel
    "纳税人、税务机关及其工作人员违反本法规定的，依《税收征收管理法》和有关法律法规追责。"
    "仅核对第15条第1款。"
    [.art15p1LegalLiabilityLink]

@[legal_model] def art15p1Mapping : LegalModel.EnumerationMapping art15p1Model :=
  art15p1Model.mapSingleExplicit
    "纳税人、税务机关及其工作人员违反本法规定的，依照《中华人民共和国税收征收管理法》和有关法律法规的规定追究法律责任。"
    [.art15p1LegalLiabilityLink]

@[norm_projection] def art15p1Projection : LegalModel.EnumerationProjection art15p1Model :=
  art15p1Mapping.statement .penalty "纳税人、税务机关及其工作人员"
    (decode := art15p1Mapping.decodeExact
      "违反本法规定的，依照《中华人民共和国税收征收管理法》和有关法律法规的规定追究法律责任"
      "纳税人、税务机关及其工作人员违反本法规定的，依照《中华人民共和国税收征收管理法》和有关法律法规的规定追究法律责任。")
    (prerequisites := ["违反本法规定"])

@[legal_model] def art16p1Model : LegalModel (List AdministrationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 16) "1"
    "本法自2019年9月1日起施行。2007年12月1日国务院公布的《中华人民共和国耕地占用税暂行条例》同时废止。").literalModel
    "本法自2019年9月1日起施行，《中华人民共和国耕地占用税暂行条例》同时废止（上游 N 结构化字段未收载“2007年12月1日国务院公布的”，该公布信息另作无投影字符映射）。"
    "仅核对第16条第1款已被上游 N 抽取的施行日与同时废止结论。"
    [.art16p1EffectiveDate, .art16p1RepealInterimReg]

@[legal_model] def art16p1Mapping : LegalModel.EnumerationMapping art16p1Model :=
  art16p1Model.mapAtoms [
    ("本法自2019年9月1日起施行", .art16p1EffectiveDate),
    ("《中华人民共和国耕地占用税暂行条例》同时废止", .art16p1RepealInterimReg)]

@[norm_projection] def art16p1Projection : LegalModel.EnumerationProjection art16p1Model :=
  art16p1Mapping.statement .effect "本法"
    (decode := fun text => do
      guard (text == "自2019年9月1日起施行；《中华人民共和国耕地占用税暂行条例》同时废止")
      let a ← art16p1Mapping.decode "本法自2019年9月1日起施行"
      let b ← art16p1Mapping.decode "《中华人民共和国耕地占用税暂行条例》同时废止"
      return a ++ b)
    (proceduralTiming := some "2019年9月1日")

@[legal_model] def art16p1MetaModel : LegalModel (List AdministrationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 16) "1"
    "2007年12月1日国务院公布的").literalModel
    "第16条明示被废止暂行条例的公布日期与公布机关为2007年12月1日国务院。"
    "上游 N 结构化字段未收载该公布日期与公布机关，保留原文逐字映射而不伪造投影。"
    [.art16p1InterimPromulgationMeta]

@[legal_model] def art16p1MetaMapping : LegalModel.EnumerationMapping art16p1MetaModel :=
  art16p1MetaModel.mapSingleExplicit
    "2007年12月1日国务院公布的"
    [.art16p1InterimPromulgationMeta]

/-! ## 回归断言 -/

example :
    declarationTimeliness.expected .established (some ⟨2025, 3, 1⟩) (some ⟨2025, 3, 31⟩) =
      { liabilityArisen := .established, timelyDeclaredAndPaid := .established } := by decide
example :
    declarationTimeliness.expected .established (some ⟨2025, 3, 1⟩) (some ⟨2025, 4, 1⟩) =
      { liabilityArisen := .established, timelyDeclaredAndPaid := .negated } := by decide
example :
    taxReviewReferral.expected .established .negated (some ⟨2025, 3, 1⟩) (some ⟨2025, 3, 31⟩) =
      { mayRequestReview := .established, opinionTimely := .established } := by decide
example :
    taxReviewReferral.expected .negated .established (some ⟨2025, 3, 1⟩) (some ⟨2025, 4, 1⟩) =
      { mayRequestReview := .established, opinionTimely := .negated } := by decide

end CnLaw.Semantics.Economic.FarmlandOccupation.Administration
