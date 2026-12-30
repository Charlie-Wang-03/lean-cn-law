import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Social.LaborDisputes.Basic

/-!
《最高人民法院关于审理工伤保险行政案件若干问题的规定》第3条第1款第（二）至（五）项、第2款。
法释〔2014〕9号，2014-06-18 公布，2014-09-01 施行。个案时际适用另核。
每次检验同一伤亡事件的一条用工关系，可能重叠的关系分别检验，不设优先顺序。
-/
namespace CnLaw.Semantics.WorkInjury.ResponsibleUnit

open CnLaw CnLaw.Organization CnLaw.Semantics.LaborDispute

/-- 单位编号仅区分身份。构造器选择待查的事实组合，不预设该关系成立。
派遣与指派分别记录送出方和接收方。转包的各要件须对应同一承包业务、同一承接方，
挂靠的聘用人须为该挂靠个人。身份尚未查清时按候选单位分别核实关系，保留待核。 -/
@[legal_model, legal_non_action] inductive Link where
  | dispatch (agency user : Nat) (dispatched duringWorkAtUser : FactStatus)
  | assignment (assigner host : Nat) (assignedToHost : FactStatus)
  | transfer (hiringUnit : Nat) (transferred violatesLawOrRegulation
      recipientIneligible hiredByRecipient doingContractWork : FactStatus)
  | affiliation (nameLender : Nat) (individualUsesName externalBusiness
      hiredByIndividual : FactStatus)
  deriving DecidableEq

/-- 转包承接方为组织或者自然人。因工伤亡与是否在用工单位工作期间等分开查明。 -/
@[legal_model] def conditions (injury : FactStatus) : Link → List FactStatus
  | .dispatch _ _ d w => [d, w, injury]
  | .assignment a h s => [FactStatus.ofBool (decide (a ≠ h)), s, injury]
  | .transfer _ t v q e w => [t, v, q, e, w, injury]
  | .affiliation _ i b e => [i, b, e, injury]

@[legal_model] def unitId : Link → Nat
  | .dispatch agency _ .. => agency
  | .assignment assigner _ .. => assigner
  | .transfer hiringUnit .. => hiringUnit
  | .affiliation nameLender .. => nameLender

/-- 已有认定时核对认定对象。对象不明保留待核，是否有认定另行输入。 -/
@[legal_model] def matchesUnit (l : Link) : Option Nat → FactStatus
  | none => .undetermined
  | some n => FactStatus.ofBool (decide (n = unitId l))

@[legal_model] def support : LegalModel (Link → FactStatus → FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "work_injury_admin_interp", "2014-06-18", .ordinary 3, "1"⟩,
                "社会保险行政部门认定下列单位为承担工伤保险责任单位的，人民法院应予支持："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "work_injury_admin_interp", "2014-06-18", .ordinary 3, "1.2"⟩,
         "（二）劳务派遣单位派遣的职工在用工单位工作期间因工伤亡的，派遣单位为承担工伤保险责任的单位；"⟩,
        .relatedProvision, "派遣单位。"⟩,
       ⟨⟨⟨.registered "work_injury_admin_interp", "2014-06-18", .ordinary 3, "1.3"⟩,
         "（三）单位指派到其他单位工作的职工因工伤亡的，指派单位为承担工伤保险责任的单位；"⟩,
        .relatedProvision, "指派单位。"⟩,
       ⟨⟨⟨.registered "work_injury_admin_interp", "2014-06-18", .ordinary 3, "1.4"⟩,
         "（四）用工单位违反法律、法规规定将承包业务转包给不具备用工主体资格的组织或者自然人，该组织或者自然人聘用的职工从事承包业务时因工伤亡的，用工单位为承担工伤保险责任的单位；"⟩,
        .relatedProvision, "违法转包的用工单位。"⟩,
       ⟨⟨⟨.registered "work_injury_admin_interp", "2014-06-18", .ordinary 3, "1.5"⟩,
         "（五）个人挂靠其他单位对外经营，其聘用的人员因工伤亡的，被挂靠单位为承担工伤保险责任的单位。"⟩,
        .relatedProvision, "被挂靠单位。"⟩]
     conclusion := "各项要件具备且社会保险行政部门认定的责任单位与该项对应单位一致时，法院应予支持。"
     scopeNote := "只审查本项的支持依据。缺少依据不推出法院应否定认定，也不直接确认劳动关系。"
     externalFacts := ["用工及聘用关系、转包违法性及承接方资格、工作情境、因工伤亡、行政认定及所指单位。"] },
   fun l injury determined named =>
     FactStatus.all (determined :: matchesUnit l named :: conditions injury l)⟩

/-- 仅第（四）（五）项可进入旧模型的两条路径。仍须检验具体要件。 -/
@[legal_model] def path : Link → Option WorkInjuryPath
  | .transfer .. => some .unlawfulTransferToIneligibleParty
  | .affiliation .. => some .individualUsingAnotherUnitsName
  | _ => none

@[legal_model] def recovery : LegalModel
    (Link → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "work_injury_admin_interp", "2014-06-18", .ordinary 3, "2"⟩,
                "前款第（四）、（五）项明确的承担工伤保险责任的单位承担赔偿责任或者社会保险经办机构从工伤保险基金支付工伤保险待遇后，有权向相关组织、单位和个人追偿。"⟩
     methods := [.literal]
     conclusion := "第（四）（五）项责任单位承担赔偿责任后、经办机构从基金支付待遇后，分别核验其追偿依据。"
     scopeNote := "依各自负担分别列出可能的追偿主体，不确定追偿对象、金额或最终受偿，不要求先有法院支持判决。"
     externalFacts := ["同一事件的用工事实及因工伤亡、对应单位承担赔偿责任、经办机构从工伤保险基金支付待遇。"] },
   fun l injury borne fund =>
     match path l with
     | none => (.negated, .negated)
     | some _ =>
       let applies := FactStatus.all (conditions injury l)
       (applies.and borne, applies.and fund)⟩

theorem dispatch_spec (a u : Nat) (d w i : FactStatus) :
    let l := Link.dispatch a u d w
    unitId l = a ∧ conditions i l = [d, w, i] ∧ path l = none := by
  exact ⟨rfl, rfl, rfl⟩

theorem assignment_spec (a h : Nat) (s i : FactStatus) :
    let l := Link.assignment a h s
    unitId l = a ∧ conditions i l =
      [if a = h then .negated else .established, s, i] ∧ path l = none := by
  by_cases e : a = h <;> simp [unitId, conditions, path, e, FactStatus.ofBool]

theorem transfer_spec (a : Nat) (t v q e w i : FactStatus) :
    let l := Link.transfer a t v q e w
    unitId l = a ∧ conditions i l = [t, v, q, e, w, i] ∧
      path l = some .unlawfulTransferToIneligibleParty := by
  exact ⟨rfl, rfl, rfl⟩

theorem affiliation_spec (a : Nat) (x b e i : FactStatus) :
    let l := Link.affiliation a x b e
    unitId l = a ∧ conditions i l = [x, b, e, i] ∧
      path l = some .individualUsingAnotherUnitsName := by
  exact ⟨rfl, rfl, rfl⟩

theorem identity_iff (l : Link) (n : Option Nat) :
    (matchesUnit l n = .established ↔ n = some (unitId l)) ∧
    (matchesUnit l n = .negated ↔ ∃ u, n = some u ∧ u ≠ unitId l) ∧
    (matchesUnit l n = .undetermined ↔ n = none) := by
  cases n <;> simp [matchesUnit, FactStatus.ofBool_eq_established_iff,
    FactStatus.ofBool_eq_negated_iff, FactStatus.ofBool_ne_undetermined]

theorem support_iff (l : Link) (i d : FactStatus) (n : Option Nat) :
    (support.expected l i d n = .established ↔
      d = .established ∧ n = some (unitId l) ∧ ∀ x ∈ conditions i l, x = .established) ∧
    (support.expected l i d n = .negated ↔
      d = .negated ∨ (∃ u, n = some u ∧ u ≠ unitId l) ∨
        ∃ x ∈ conditions i l, x = .negated) := by
  simp only [support, FactStatus.all_eq_established_iff, FactStatus.all_eq_negated_iff,
    List.mem_cons, forall_eq_or_imp, exists_eq_or_imp, (identity_iff l n).1,
    (identity_iff l n).2.1, iff_self, and_self]

theorem support_pending_iff (l : Link) (i d : FactStatus) (n : Option Nat) :
    let xs := d :: matchesUnit l n :: conditions i l
    support.expected l i d n = .undetermined ↔
      (∀ x ∈ xs, x ≠ .negated) ∧ ∃ x ∈ xs, x = .undetermined :=
  FactStatus.all_eq_undetermined_iff _

theorem receiving_unit_error (a u : Nat) (different : a ≠ u) :
    let l := Link.dispatch a u .established .established
    support.expected l .established .established (some a) = .established ∧
    support.expected l .established .established (some u) = .negated ∧
    support.expected l .established .established none = .undetermined := by
  simp [support, matchesUnit, unitId, Ne.symm different, conditions, FactStatus.ofBool,
    FactStatus.all, FactStatus.and]

theorem work_period_boundary (a u : Nat) (w : FactStatus) :
    support.expected (.dispatch a u .established w) .established .established (some a) = w := by
  cases w <;> simp [support, matchesUnit, unitId, conditions, FactStatus.ofBool,
    FactStatus.all, FactStatus.and]

theorem recovery_excluded (l : Link) (h : path l = none) (i b f : FactStatus) :
    recovery.expected l i b f = (.negated, .negated) := by
  simp [recovery, h]

theorem recovery_exact (l : Link) (p : WorkInjuryPath) (h : path l = some p)
    (i b f : FactStatus) :
    let r := recovery.expected l i b f
    r.1 = FactStatus.all (b :: conditions i l) ∧
    r.2 = FactStatus.all (f :: conditions i l) := by
  simp only [recovery, h, FactStatus.all]
  cases FactStatus.all (conditions i l) <;> cases b <;> cases f <;> decide

/-- 对两个主体分别适用。缺一必要条件即排除本款依据，否则保留未查明的负担。 -/
theorem recovery_iff (l : Link) (p : WorkInjuryPath) (h : path l = some p)
    (i b f : FactStatus) :
    let r := recovery.expected l i b f
    ∀ pair ∈ [(r.1, b), (r.2, f)],
      let xs := pair.2 :: conditions i l
      (pair.1 = .established ↔ ∀ x ∈ xs, x = .established) ∧
      (pair.1 = .negated ↔ ∃ x ∈ xs, x = .negated) ∧
      (pair.1 = .undetermined ↔ (∀ x ∈ xs, x ≠ .negated) ∧ ∃ x ∈ xs, x = .undetermined) := by
  simp [List.mem_cons, (recovery_exact l p h i b f).1, (recovery_exact l p h i b f).2,
    FactStatus.all_eq_established_iff, FactStatus.all_eq_negated_iff,
    FactStatus.all_eq_undetermined_iff]

/-- 事实已查清时，两项肯定结论分别等价于原有模型中相应主体在名单内。 -/
theorem confirmed_membership (l : Link) (p : WorkInjuryPath) (h : path l = some p)
    (i : FactStatus) (ok : ∀ x ∈ conditions i l, x = .established) (b f : Bool) :
    let r := recovery.expected l i (.ofBool b) (.ofBool f)
    let claimants := workInjuryRecovery p b f
    (r.1 = .established ↔ .payingUnit (workInjuryResponsibility p) ∈ claimants) ∧
    (r.2 = .established ↔ .socialInsuranceAgency ∈ claimants) := by
  have ha := (FactStatus.all_eq_established_iff _).mpr ok
  simp [recovery, h, ha, (work_injury_recovery_membership p b f).1,
    (work_injury_recovery_membership p b f).2, FactStatus.ofBool_eq_established_iff,
    FactStatus.and_eq_established_iff]

theorem pending_transfer (a : Nat) (q : FactStatus) :
    let l := Link.transfer a .established .established q .established .established
    support.expected l .established .established (some a) = q ∧
    recovery.expected l .established .negated .established = (.negated, q) := by
  cases q <;> simp [support, recovery, path, conditions, matchesUnit, unitId,
    FactStatus.ofBool, FactStatus.all, FactStatus.and]

theorem assignment_boundary (a h : Nat) (s : FactStatus) :
    support.expected (.assignment a h s) .established .established (some a) =
      if a = h then .negated else s := by
  by_cases e : a = h <;> cases s <;>
    simp [support, matchesUnit, unitId, conditions, e, FactStatus.ofBool,
      FactStatus.all, FactStatus.and]

theorem personal_affiliation (a : Nat) (x : FactStatus) :
    let l := Link.affiliation a x .established .established
    support.expected l .established .established (some a) = x ∧
    recovery.expected l .established .established .negated = (x, .negated) := by
  cases x <;> simp [support, recovery, path, conditions, matchesUnit, unitId,
    FactStatus.ofBool, FactStatus.all, FactStatus.and]

theorem provision_locations :
    (support.provision :: support.reading.supporting.map (fun s => s.source.provision) ++
      [recovery.provision]).map (fun p => (p.article, p.paragraph)) =
    [(.ordinary 3, "1"), (.ordinary 3, "1.2"), (.ordinary 3, "1.3"),
     (.ordinary 3, "1.4"), (.ordinary 3, "1.5"), (.ordinary 3, "2")] := by decide

/-- 第（二）至（五）项各取一个待核样例。0、1 仅区分示例中的角色，
不限制实际编号，也不以样例中的事实状态代替个案输入。 -/
@[legal_model] def linkKinds : LegalModel (List Link) :=
  ⟨{ support.reading with
     conclusion := "依次列出劳务派遣、指派、转包与个人挂靠四类待核关系。"
     scopeNote := "仅列关系类型。是否满足各项要件及认定对象是否正确，仍由具体事实决定。" },
   [.dispatch 0 1 .undetermined .undetermined,
    .assignment 0 1 .undetermined,
    .transfer 0 .undetermined .undetermined .undetermined .undetermined .undetermined,
    .affiliation 0 .undetermined .undetermined .undetermined]⟩

@[legal_model] def linkTerms : LegalModel.EnumerationMapping linkKinds :=
  { entries := [
      ("劳务派遣单位派遣的职工", [.dispatch 0 1 .undetermined .undetermined]),
      ("单位指派到其他单位工作的职工", [.assignment 0 1 .undetermined]),
      ("将承包业务转包给不具备用工主体资格的组织或者自然人",
       [.transfer 0 .undetermined .undetermined .undetermined .undetermined .undetermined]),
      ("个人挂靠其他单位对外经营", [.affiliation 0 .undetermined .undetermined .undetermined])] }

/-- 逐项核对词组与关系的顺序，防止互换两项后仍然覆盖同一集合。 -/
theorem link_terms_ordered :
    linkTerms.terms = ["劳务派遣单位派遣的职工", "单位指派到其他单位工作的职工",
      "将承包业务转包给不具备用工主体资格的组织或者自然人", "个人挂靠其他单位对外经营"] ∧
    linkTerms.entries.map Prod.snd = linkKinds.expected.map (fun l => [l]) ∧
    linkTerms.entries.flatMap Prod.snd = linkKinds.expected ∧
    linkKinds.supporting.map (fun src => (src.provision.paragraph, src.quotation)) =
      (linkTerms.terms.zip [
        ("1.2", "（二）", "在用工单位工作期间因工伤亡的，派遣单位为承担工伤保险责任的单位；"),
        ("1.3", "（三）", "因工伤亡的，指派单位为承担工伤保险责任的单位；"),
        ("1.4", "（四）用工单位违反法律、法规规定", "，该组织或者自然人聘用的职工从事承包业务时因工伤亡的，用工单位为承担工伤保险责任的单位；"),
        ("1.5", "（五）", "，其聘用的人员因工伤亡的，被挂靠单位为承担工伤保险责任的单位。")]).map
        (fun (term, loc, pre, post) => (loc, pre ++ term ++ post)) := by
  exact ⟨rfl, rfl, rfl, by decide +kernel⟩

/-- 即使指派与因工伤亡均已确认，认定接收单位也不能获得第（三）项支持。 -/
theorem assignment_host_error (a h : Nat) :
    support.expected (.assignment a h .established) .established .established (some h) =
      .negated := by
  by_cases e : a = h
  · subst h
    simp [assignment_boundary]
  · simp [support, matchesUnit, unitId, conditions, e, Ne.symm e, FactStatus.ofBool,
      FactStatus.all, FactStatus.and]

/-- 第1款引句中的认定事实、对象条件和审查效果。 -/
@[legal_model, legal_non_action] inductive SupportElement where
  | administrativeDesignation
  | correspondingResponsibleUnit
  | mandatoryJudicialSupport
  deriving DecidableEq

@[legal_model] def supportElements : LegalModel (List SupportElement) :=
  ⟨{ support.reading with
     conclusion := "行政认定及其责任单位与所列情形相符，是法院应予支持的依据。" },
   [.administrativeDesignation, .correspondingResponsibleUnit, .mandatoryJudicialSupport]⟩

@[legal_model] def supportTerms : LegalModel.EnumerationMapping supportElements :=
  { entries := [
      ("社会保险行政部门认定", [.administrativeDesignation]),
      ("下列单位为承担工伤保险责任单位的，", [.correspondingResponsibleUnit]),
      ("人民法院应予支持：", [.mandatoryJudicialSupport])] }

theorem support_terms_exact :
    supportTerms.entries.flatMap Prod.snd = supportElements.expected ∧
    String.join supportTerms.terms = support.quotation ∧
    supportTerms.decode "社会保险行政部门认定" = some [.administrativeDesignation] ∧
    supportTerms.decode "下列单位为承担工伤保险责任单位的，" = some [.correspondingResponsibleUnit] ∧
    supportTerms.decode "人民法院应予支持：" = some [.mandatoryJudicialSupport] := by decide

/-- 第2款的回指、两种负担、追偿权及其对象范围。对象类别不确定个案义务人。 -/
@[legal_model, legal_non_action] inductive RecoveryElement where
  | eligiblePath (p : WorkInjuryPath)
  | unitLiability
  | alternativeFundPayment
  | recourseRight
  | relatedOrganization
  | relatedUnit
  | relatedIndividual
  deriving DecidableEq

@[legal_model] def recoveryElements : LegalModel (List RecoveryElement) :=
  ⟨{ recovery.reading with
     conclusion := "限转包、个人挂靠两项，依各自负担核验追偿权，对象限于相关组织、单位和个人。" },
   [.eligiblePath .unlawfulTransferToIneligibleParty, .eligiblePath .individualUsingAnotherUnitsName,
    .unitLiability, .alternativeFundPayment, .recourseRight,
    .relatedOrganization, .relatedUnit, .relatedIndividual]⟩

@[legal_model] def recoveryTerms : LegalModel.EnumerationMapping recoveryElements :=
  { entries := [
      ("前款第（四）、（五）项明确的", [.eligiblePath .unlawfulTransferToIneligibleParty,
        .eligiblePath .individualUsingAnotherUnitsName]),
      ("承担工伤保险责任的单位承担赔偿责任", [.unitLiability]),
      ("或者社会保险经办机构从工伤保险基金支付工伤保险待遇后，", [.alternativeFundPayment]),
      ("有权向相关组织、单位和个人追偿。", [.recourseRight, .relatedOrganization, .relatedUnit,
        .relatedIndividual])] }

theorem recovery_terms_exact :
    recoveryTerms.entries.flatMap Prod.snd = recoveryElements.expected ∧
    String.join recoveryTerms.terms = recovery.quotation ∧
    recoveryTerms.decode "前款第（四）、（五）项明确的" =
      some [.eligiblePath .unlawfulTransferToIneligibleParty, .eligiblePath .individualUsingAnotherUnitsName] ∧
    recoveryTerms.decode "承担工伤保险责任的单位承担赔偿责任" = some [.unitLiability] ∧
    recoveryTerms.decode "或者社会保险经办机构从工伤保险基金支付工伤保险待遇后，" =
      some [.alternativeFundPayment] ∧
    recoveryTerms.decode "有权向相关组织、单位和个人追偿。" =
      some [.recourseRight, .relatedOrganization, .relatedUnit, .relatedIndividual] := by decide +kernel

end CnLaw.Semantics.WorkInjury.ResponsibleUnit
