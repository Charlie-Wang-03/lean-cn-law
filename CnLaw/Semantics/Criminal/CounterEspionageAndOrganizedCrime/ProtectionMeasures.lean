import CnLaw.Semantics.Criminal.CounterEspionageAndOrganizedCrime.OrganizedCrimeOfficialLiabilityAndCooperation
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.LegalModel.Builders

/-!
# 《中华人民共和国反有组织犯罪法》第62至64条：并用保护措施的分工与可保护对象

2021-12-24 通过，2022-05-01 施行。国家市场监督管理总局公布的法律全文
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_585ed2375e814e0e89d604acc1e25918.html

在本版适用范围内，按同案同一对象审核。第62条计算缺口，肯定表示已证实遗漏，
否定包括不适用，不能据此确认措施整体合法。各项履行均在应履行节点核实。
第63、64条计算可选择的依据。三值输入均须外核，证据不足保留待定。
-/

namespace CnLaw.Semantics.Criminal.CounterEspionageAndOrganizedCrime.ProtectionMeasures
open CnLaw CnLaw.Organization

@[legal_model] def police : LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_08_003", "2021-12-24", .ordinary 62, "1"⟩,
      "采取本法第六十一条第三项、第四项规定的保护措施，由公安机关执行。根据本法第六十一条第五项规定，变更被保护人员身份的，由国务院公安部门批准和组织实施。"⟩
    "第三项禁止接触、第四项人身和住宅专门保护分别核公安机关执行缺口。"
    "就每项措施核对第61条项次依据。其他依据下同名措施不自动归入。"
    (fun applies executed =>
      applies.and executed.not)

@[legal_model] def identity : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_08_003", "2021-12-24", .ordinary 62, "1"⟩,
      "采取本法第六十一条第三项、第四项规定的保护措施，由公安机关执行。根据本法第六十一条第五项规定，变更被保护人员身份的，由国务院公安部门批准和组织实施。"⟩
    "第五项变更身份时，国务院公安部门批准与组织实施任缺一项即有缺口。"
    "变更身份依据及两环节的机关归属分别外核，不凭住所或工作变化认定变更身份。"
    (fun change approved organized =>
      change.and (approved.and organized).not)

@[legal_model] def assistance : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_08_003", "2021-12-24", .ordinary 62, "2"⟩,
      "公安机关、人民检察院、人民法院依法采取保护措施，有关单位和个人应当配合。"⟩
    "公检法依法采取措施时，检查有关单位或个人的配合缺口。"
    "依法采取须独立核实，不能从有权采取或第一款程序未发现缺口推得。"
    (fun lawfulAdoption related cooperated =>
      (lawfulAdoption.and related).and cooperated.not)

@[legal_model] def reference : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_08_003", "2021-12-24", .ordinary 63, "1"⟩,
      "实施有组织犯罪的人员配合侦查、起诉、审判等工作，对侦破案件或者查明案件事实起到重要作用的，可以参照证人保护的规定执行。"⟩
    "实施者配合且对侦破或查明事实起重要作用时，可参照证人保护规定。"
    "重要作用须针对该配合另核。仅判可参照，不推出已参照或必须采取。"
    (fun offender cooperation solving clarification =>
      offender.and (cooperation.and (solving.or clarification)))

@[legal_model] def staff : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_08_003", "2021-12-24", .ordinary 64, "1"⟩,
      "对办理有组织犯罪案件的执法、司法工作人员及其近亲属，可以采取人身保护、禁止特定的人接触等保护措施。"⟩
    "办理该类案件的执法或司法人员本人及近亲属可受人身保护、禁止特定的人接触等措施保护。"
    "以同一工作人员为关联点，核对对象是否本人或其近亲属。列举不封闭，具体其他措施仍须审查。"
    (fun handling enforcement judicial self closeKin =>
      (handling.and (enforcement.or judicial)).and (self.or closeKin))

/-- 第62条第1款完整原文与两个实际计算入口同源。 -/
theorem procedure_sources_exact : police.reading.source =
    ⟨⟨.registered "cn_08_003", "2021-12-24", .ordinary 62, "1"⟩,
      "采取本法第六十一条第三项、第四项规定的保护措施，由公安机关执行。根据本法第六十一条第五项规定，变更被保护人员身份的，由国务院公安部门批准和组织实施。"⟩ ∧ identity.reading.source = police.reading.source := by exact ⟨rfl, rfl⟩

/-- 第62条第2款的实际配合缺口计算入口的来源。 -/
theorem assistance_source_exact : assistance.reading.source =
    ⟨⟨.registered "cn_08_003", "2021-12-24", .ordinary 62, "2"⟩,
      "公安机关、人民检察院、人民法院依法采取保护措施，有关单位和个人应当配合。"⟩ := rfl

/-- 人大常委会公报 2022 年第 1 期第 8 页的第 63 条来源定位及原文。 -/
theorem reference_source_exact : reference.reading.source =
    ⟨⟨.registered "cn_08_003", "2021-12-24", .ordinary 63, "1"⟩,
      "实施有组织犯罪的人员配合侦查、起诉、审判等工作，对侦破案件或者查明案件事实起到重要作用的，可以参照证人保护的规定执行。"⟩ := rfl

/-- 同一公报第 8 页的第 64 条来源定位及原文。 -/
theorem staff_source_exact : staff.reading.source =
    ⟨⟨.registered "cn_08_003", "2021-12-24", .ordinary 64, "1"⟩,
      "对办理有组织犯罪案件的执法、司法工作人员及其近亲属，可以采取人身保护、禁止特定的人接触等保护措施。"⟩ := rfl

/-- 同一保护方案中各项的适用与执行。第（三）（四）项分别核对，互不代替。 -/
@[legal_model] structure Plan where
  contactBan : FactStatus
  contactByPolice : FactStatus
  personalAndHome : FactStatus
  specialByPolice : FactStatus
  identityChange : FactStatus
  ministryApproved : FactStatus
  ministryOrganized : FactStatus

@[legal_model] def procedureGap : LegalModel (Plan → FactStatus) :=
  police.withRelatedSources [(identity.reading.source, "第五项身份变更另核两环节。")]
    (fun p : Plan =>
      (police.expected p.contactBan p.contactByPolice).or
        ((police.expected p.personalAndHome p.specialByPolice).or
          (identity.expected p.identityChange p.ministryApproved p.ministryOrganized)))
    (conclusion := "并用时逐项查第62条第1款程序，任一确定缺口不被其他项履行或待核抵消。")
    (scopeNote := "仅核第61条第三至五项对应的执行、批准和组织实施。")

/-- 并用计算入口继承公安执行的完整款来源，并关联身份程序来源。 -/
theorem procedure_gap_source_exact :
    procedureGap.reading.source = police.reading.source ∧
    procedureGap.supporting = [identity.reading.source] := by exact ⟨rfl, rfl⟩

open CnLaw.Semantics.Criminal.CounterEspionageAndOrganizedCrime.OrganizedCrimeOfficialLiabilityAndCooperation in
/-- 第61条保护条件已满足且第三至五项并用、第五项确有身份变更时，
新方案的缺口等于原模型逐项权限核验取反后的析取。配合义务另核。 -/
theorem concurrent_eq_individual (f : ProtectionAndSafeguardFact)
    (risk : f.protectedSubjectAtRisk = .established) (contact home approval organized : FactStatus) :
    procedureGap.expected
      ⟨.established, contact, .established, home, .established, approval, organized⟩ =
    (art62ProtectionCompetence.expected
      { f with measure := .banSpecificPersonContact, executedByPolice := contact }).1.not.or
      ((art62ProtectionCompetence.expected
        { f with measure := .dedicatedPersonalAndHomeProtection, executedByPolice := home }).1.not.or
        (art62ProtectionCompetence.expected
          { f with measure := .changeIdentityRelocate,
                   approvedAndOrganizedByMps := approval.and organized }).1.not) := by
  simp [procedureGap, LegalModel.withRelatedSources, police, identity, LegalModel.literal,
    art62ProtectionCompetence, risk, inScope, FactStatus.established_or, FactStatus.established_and]

theorem gap_iff (p : Plan) :
    procedureGap.expected p = .established ↔
      (p.contactBan = .established ∧ p.contactByPolice = .negated) ∨
      (p.personalAndHome = .established ∧ p.specialByPolice = .negated) ∨
      (p.identityChange = .established ∧
        (p.ministryApproved = .negated ∨ p.ministryOrganized = .negated)) := by
  simp only [procedureGap, LegalModel.withRelatedSources, police, identity, LegalModel.literal,
    FactStatus.or_eq_established_iff, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem no_gap_iff (p : Plan) :
    procedureGap.expected p = .negated ↔
      (p.contactBan = .negated ∨ p.contactByPolice = .established) ∧
      (p.personalAndHome = .negated ∨ p.specialByPolice = .established) ∧
      (p.identityChange = .negated ∨
        p.ministryApproved = .established ∧ p.ministryOrganized = .established) := by
  simp only [procedureGap, LegalModel.withRelatedSources, police, identity, LegalModel.literal,
    FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

/-- 全部方案的待核边界：没有已证实缺口，但也不能排除每一项缺口。 -/
theorem gap_pending_iff (p : Plan) :
    procedureGap.expected p = .undetermined ↔
      ¬ ((p.contactBan = .established ∧ p.contactByPolice = .negated) ∨
        (p.personalAndHome = .established ∧ p.specialByPolice = .negated) ∨
        (p.identityChange = .established ∧
          (p.ministryApproved = .negated ∨ p.ministryOrganized = .negated))) ∧
      ¬ ((p.contactBan = .negated ∨ p.contactByPolice = .established) ∧
        (p.personalAndHome = .negated ∨ p.specialByPolice = .established) ∧
        (p.identityChange = .negated ∨
          p.ministryApproved = .established ∧ p.ministryOrganized = .established)) := by
  rw [FactStatus.eq_undetermined_iff_not_established_and_not_negated]
  simp only [Ne, gap_iff, no_gap_iff]

/-- 身份变更成立且批准待核时，仅组织实施确定缺失或其他措施已出错才能确定缺口。 -/
theorem approval_pending (p : Plan) (hc : p.identityChange = .established)
    (ha : p.ministryApproved = .undetermined) :
    procedureGap.expected p = .undetermined ↔
      (p.contactBan ≠ .established ∨ p.contactByPolice ≠ .negated) ∧
      (p.personalAndHome ≠ .established ∨ p.specialByPolice ≠ .negated) ∧
      p.ministryOrganized ≠ .negated := by
  rw [FactStatus.eq_undetermined_iff_not_established_and_not_negated]
  simp [Ne, gap_iff, no_gap_iff, hc, ha]
  grind

/-- 两项均由公安执行，身份变更已获批准，结果仍恰由组织实施证据决定。 -/
theorem organization_decisive (o : FactStatus) :
    procedureGap.expected
      ⟨.established, .established, .established, .established, .established, .established, o⟩ =
      o.not := by
  cases o <;> rfl

theorem assistance_gap_iff (a r c : FactStatus) :
    assistance.expected a r c = .established ↔
      (a = .established ∧ r = .established) ∧ c = .negated := by
  simp only [assistance, LegalModel.literal, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff]

theorem assistance_no_gap_iff (a r c : FactStatus) :
    assistance.expected a r c = .negated ↔
      (a = .negated ∨ r = .negated) ∨ c = .established := by
  simp only [assistance, LegalModel.literal, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff]

theorem adoption_unresolved (a : FactStatus) :
    assistance.expected a .established .negated = a := by
  cases a <;> rfl

theorem reference_iff (o c s f : FactStatus) :
    reference.expected o c s f = .established ↔
      o = .established ∧ c = .established ∧ (s = .established ∨ f = .established) := by
  simp only [reference, LegalModel.literal, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff]

theorem reference_excluded_iff (o c s f : FactStatus) :
    reference.expected o c s f = .negated ↔
      o = .negated ∨ c = .negated ∨ (s = .negated ∧ f = .negated) := by
  simp only [reference, LegalModel.literal, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff]

theorem staff_iff (h e j s k : FactStatus) :
    staff.expected h e j s k = .established ↔
      (h = .established ∧ (e = .established ∨ j = .established)) ∧
        (s = .established ∨ k = .established) := by
  simp only [staff, LegalModel.literal, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff]

theorem staff_excluded_iff (h e j s k : FactStatus) :
    staff.expected h e j s k = .negated ↔
      (h = .negated ∨ (e = .negated ∧ j = .negated)) ∨
        (s = .negated ∧ k = .negated) := by
  simp only [staff, LegalModel.literal, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff]

/-- 每条线索对应一名工作人员及其与拟保护对象的关系。 -/
@[legal_model] structure Link where
  handlesCase : FactStatus
  enforcement : FactStatus
  judicial : FactStatus
  samePerson : FactStatus
  closeKin : FactStatus

/-- 审查同一对象时，未查尽的关联用待定尾项表示，不能对空表默认封闭。 -/
@[legal_model] def available :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      List Link → Bool → FactStatus) :=
  reference.withRelatedSources [(staff.reading.source, "另有第64条直接保护的独立对象范围。")]
    (fun o c s f links complete =>
      (reference.expected o c s f).or
        ((FactStatus.any (links.map fun l =>
          staff.expected l.handlesCase l.enforcement l.judicial l.samePerson l.closeKin)).or
          (if complete then .negated else .undetermined)))
    (conclusion := "两条中至少一种保护依据成立。先按同一工作人员匹配，再合并多名工作人员的结果。")
    (scopeNote := "仅为筛选可选依据。否定仅排除这两条路径，不排除第61条等其他依据。")

theorem available_iff (o c s f : FactStatus) (ls : List Link) (complete : Bool) :
    available.expected o c s f ls complete = .established ↔
      (o = .established ∧ c = .established ∧ (s = .established ∨ f = .established)) ∨
      ∃ l ∈ ls, (l.handlesCase = .established ∧
        (l.enforcement = .established ∨ l.judicial = .established)) ∧
        (l.samePerson = .established ∨ l.closeKin = .established) := by
  cases complete <;>
    simp [available, LegalModel.withRelatedSources, FactStatus.or_eq_established_iff,
      FactStatus.any_eq_established_iff, reference_iff, staff_iff]

theorem exhausted_iff (o c s f : FactStatus) (ls : List Link) (complete : Bool) :
    available.expected o c s f ls complete = .negated ↔
      reference.expected o c s f = .negated ∧
      (∀ l ∈ ls, staff.expected l.handlesCase l.enforcement l.judicial
        l.samePerson l.closeKin = .negated) ∧ complete = true := by
  cases complete <;>
    simp [available, LegalModel.withRelatedSources, FactStatus.or_eq_negated_iff,
      FactStatus.any_eq_negated_iff]

theorem incomplete_pending (o c s f : FactStatus) (ls : List Link)
    (h : available.expected o c s f ls false ≠ .established) :
    available.expected o c s f ls false = .undetermined := by
  exact (FactStatus.eq_undetermined_iff_not_established_and_not_negated _).2
    ⟨h, by simp [exhausted_iff]⟩

-- 禁止接触已由公安执行，不能补救另一措施执行主体错误。身份变更待核也不抵消该错误。
example : procedureGap.expected
    ⟨.established, .established, .established, .negated,
      .undetermined, .established, .undetermined⟩ = .established := by decide

-- 有组织实施但无批准，与已批准但组织实施待核不同。
example : identity.expected .established .negated .established = .established ∧
    identity.expected .established .established .undetermined = .undetermined ∧
    identity.expected .negated .negated .negated = .negated := by decide

-- 依法采取待核且未配合时，主体有关和无关的结果不同。
example : assistance.expected .undetermined .established .negated = .undetermined ∧
    assistance.expected .undetermined .negated .negated = .negated ∧
    assistance.expected .established .established .negated = .established := by decide

-- 仅能证实对查明事实起重要作用即可。两种重要作用都未获肯定时须区分待定与否定。
example : reference.expected .established .established .negated .established = .established ∧
    reference.expected .established .established .negated .undetermined = .undetermined ∧
    reference.expected .established .established .negated .negated = .negated := by decide

-- 甲办案，乙是对象的近亲属。只有乙也办案时才由此打开直接保护路径。
example :
    let a : Link := ⟨.established, .established, .negated, .negated, .negated⟩
    let b : Link := ⟨.negated, .negated, .established, .negated, .established⟩
    let check := available.expected .negated .undetermined .undetermined .undetermined
    check [a, b] true = .negated ∧ check [a, b] false = .undetermined ∧
      check [a, { b with handlesCase := .established }] true = .established ∧
      check [a, { b with handlesCase := .established }] false = .established := by decide

/-- 规范审查维度，区分程序、适用对象及开放列举的范围。 -/
@[legal_model, legal_non_action] inductive Facet where
  | contactPolice | homePolice | centralApproval | centralOrganization | relatedParty
  | witnessReference | personalScope | contactScope | openScope
  deriving DecidableEq, Repr

@[legal_model] def policeClause : LegalModel (List Facet) :=
  LegalModel.literal
    ⟨⟨.registered "cn_08_003", "2021-12-24", .ordinary 62, "1"⟩,
      "采取本法第六十一条第三项、第四项规定的保护措施，由公安机关执行。"⟩
    "第三项、第四项保护措施由公安机关执行。"
    "分别核对两项措施。" [.contactPolice, .homePolice]

@[legal_model] def policeMap : LegalModel.EnumerationMapping policeClause :=
  policeClause.mapSingleExplicit
    "采取本法第六十一条第三项、第四项规定的保护措施，由公安机关执行"
    [.contactPolice, .homePolice]

@[norm_projection] def policeProjection : LegalModel.EnumerationProjection policeClause :=
  policeMap.statement .procedure "公安机关"
    (decode := policeMap.decodeExact "执行本法第六十一条第三项、第四项规定的保护措施"
      "采取本法第六十一条第三项、第四项规定的保护措施，由公安机关执行")
    (prerequisites := ["采取本法第六十一条第三项、第四项规定的保护措施"])

@[legal_model] def identityClause : LegalModel (List Facet) :=
  LegalModel.literal
    ⟨⟨.registered "cn_08_003", "2021-12-24", .ordinary 62, "1"⟩,
      "根据本法第六十一条第五项规定，变更被保护人员身份的，由国务院公安部门批准和组织实施。"⟩
    "变更身份由国务院公安部门批准和组织实施。"
    "分别核对批准与组织实施。" [.centralApproval, .centralOrganization]

@[legal_model] def identityMap : LegalModel.EnumerationMapping identityClause :=
  identityClause.mapSingleExplicit
    "根据本法第六十一条第五项规定，变更被保护人员身份的，由国务院公安部门批准和组织实施"
    [.centralApproval, .centralOrganization]

@[norm_projection] def identityProjection : LegalModel.EnumerationProjection identityClause :=
  identityMap.statement .procedure "国务院公安部门"
    (decode := identityMap.decodeExact "批准和组织实施变更被保护人员身份"
      "根据本法第六十一条第五项规定，变更被保护人员身份的，由国务院公安部门批准和组织实施")
    (prerequisites := ["根据本法第六十一条第五项规定，变更被保护人员身份"])

@[legal_model] def assistanceClause : LegalModel (List Facet) :=
  assistance.withExpected [.relatedParty]

@[legal_model] def assistanceMap : LegalModel.EnumerationMapping assistanceClause :=
  assistanceClause.mapSingleExplicit
    "公安机关、人民检察院、人民法院依法采取保护措施，有关单位和个人应当配合"
    [.relatedParty]

@[norm_projection] def assistanceProjection : LegalModel.EnumerationProjection assistanceClause :=
  assistanceMap.statement .duty "有关单位和个人"
    (decode := assistanceMap.decodeExact "配合公安机关、人民检察院、人民法院依法采取保护措施"
      "公安机关、人民检察院、人民法院依法采取保护措施，有关单位和个人应当配合")
    (prerequisites := ["公安机关、人民检察院、人民法院依法采取保护措施"])

@[legal_model] def referenceClause : LegalModel (List Facet) :=
  reference.withExpected [.witnessReference]

@[legal_model] def referenceMap : LegalModel.EnumerationMapping referenceClause :=
  referenceClause.mapSingleExplicit
    "实施有组织犯罪的人员配合侦查、起诉、审判等工作，对侦破案件或者查明案件事实起到重要作用的，可以参照证人保护的规定执行"
    [.witnessReference]

@[legal_model] def staffClause : LegalModel (List Facet) :=
  staff.withExpected [.personalScope, .contactScope, .openScope]

@[legal_model] def staffMap : LegalModel.EnumerationMapping staffClause :=
  staffClause.mapSingleExplicit
    "对办理有组织犯罪案件的执法、司法工作人员及其近亲属，可以采取人身保护、禁止特定的人接触等保护措施"
    [.personalScope, .contactScope, .openScope]

/-- 精确锁定同一完整款中的两个摘录及各自的维度，防止交叉绑定。 -/
theorem paragraph62_facet_binding :
    policeClause.reading.source = ⟨⟨.registered "cn_08_003", "2021-12-24", .ordinary 62, "1"⟩,
      "采取本法第六十一条第三项、第四项规定的保护措施，由公安机关执行。"⟩ ∧
    identityClause.reading.source = ⟨⟨.registered "cn_08_003", "2021-12-24", .ordinary 62, "1"⟩,
      "根据本法第六十一条第五项规定，变更被保护人员身份的，由国务院公安部门批准和组织实施。"⟩ ∧
    policeMap.entries = [("采取本法第六十一条第三项、第四项规定的保护措施，由公安机关执行", [.contactPolice, .homePolice])] ∧
    identityMap.entries = [("根据本法第六十一条第五项规定，变更被保护人员身份的，由国务院公安部门批准和组织实施", [.centralApproval, .centralOrganization])] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 两个映射条目按原顺序加句号，恰好还原两个实际计算入口所引用的完整款。 -/
theorem paragraph62_exact_decomposition :
    ∃ first second : String,
      policeMap.entries = [(first, [.contactPolice, .homePolice])] ∧
      identityMap.entries = [(second, [.centralApproval, .centralOrganization])] ∧
      policeClause.reading.source.quotation = first ++ "。" ∧
      identityClause.reading.source.quotation = second ++ "。" ∧
      police.reading.source.quotation = policeClause.reading.source.quotation ++ identityClause.reading.source.quotation ∧
      police.reading.source.quotation = first ++ "。" ++ second ++ "。" ∧
      identity.reading.source.quotation = first ++ "。" ++ second ++ "。" ∧
      procedureGap.reading.source.quotation = first ++ "。" ++ second ++ "。" := by
  refine ⟨"采取本法第六十一条第三项、第四项规定的保护措施，由公安机关执行",
    "根据本法第六十一条第五项规定，变更被保护人员身份的，由国务院公安部门批准和组织实施", ?_⟩
  simp only [String.reduceAppend]
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
  simp [police, policeClause, identityClause, LegalModel.literal]

/-- 第二款映射原文加句号，恰好还原配合义务计算入口所引用的完整款。 -/
theorem paragraph62_assistance_decomposition :
    ∃ excerpt : String,
      assistanceMap.entries = [(excerpt, [.relatedParty])] ∧
      assistance.reading.source.quotation = excerpt ++ "。" := by
  refine ⟨"公安机关、人民检察院、人民法院依法采取保护措施，有关单位和个人应当配合", ?_⟩
  simp only [String.reduceAppend]
  exact ⟨rfl, rfl⟩

/-- 两个句子投影分别解码自己的维度并拒绝交叉解码。 -/
theorem paragraph62_projection_decode : policeProjection.decode "执行本法第六十一条第三项、第四项规定的保护措施" =
    some [.contactPolice, .homePolice] ∧
    identityProjection.decode "批准和组织实施变更被保护人员身份" =
    some [.centralApproval, .centralOrganization] ∧
    policeProjection.decode "批准和组织实施变更被保护人员身份" = none ∧
    identityProjection.decode "执行本法第六十一条第三项、第四项规定的保护措施" = none := by
  simp [policeProjection, identityProjection, LegalModel.EnumerationMapping.statement,
    LegalModel.EnumerationProjection.statement, LegalModel.EnumerationMapping.decodeExact,
    LegalModel.EnumerationMapping.decode, policeMap, identityMap, LegalModel.mapSingleExplicit, LegalModel.EnumerationMapping.singleExplicit, guard]

end CnLaw.Semantics.Criminal.CounterEspionageAndOrganizedCrime.ProtectionMeasures
