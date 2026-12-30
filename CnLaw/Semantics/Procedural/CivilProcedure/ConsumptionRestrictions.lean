import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-! 法释〔2015〕17号修正，2015-07-22施行。 -/
namespace CnLaw.Semantics.Procedural.CivilProcedure.ConsumptionRestrictions
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive AssociatedPerson where
  | legalRepresentative | principalResponsible | directlyResponsible | actualController
  deriving DecidableEq, Repr
@[legal_model] def roleName : AssociatedPerson → String
  | .legalRepresentative => "法定代表人"
  | .principalResponsible => "主要负责人"
  | .directlyResponsible => "影响债务履行的直接责任人员"
  | .actualController => "实际控制人"
@[legal_model, legal_non_action] inductive Actor where
  | unit | associated (role : AssociatedPerson) | other | unknown
  deriving DecidableEq, Repr
@[legal_model] def coveredActor : Actor → FactStatus
  | .unit | .associated _ => .established
  | .other => .negated
  | .unknown => .undetermined
@[legal_model] def associatedActor : Actor → FactStatus
  | .associated _ => .established
  | .unit | .other => .negated
  | .unknown => .undetermined
attribute [legal_auxiliary "本条列举范围之外的主体，其他限制另行判断"] Actor.other
attribute [legal_auxiliary "主体身份尚未核定的事实状态"] Actor.unknown
@[legal_model] structure UnitFacts where
  unitDebtor : FactStatus
  measure : FactStatus
  actor : Actor
  listedActivity : FactStatus
  privatePurpose : FactStatus
  personalProperty : FactStatus
  application : FactStatus
  verified : FactStatus
@[legal_model] structure NecessaryFacts where
  restrictedDebtor : FactStatus
  necessary : FactStatus
  prohibitedActivity : FactStatus
  application : FactStatus
  approvalBefore : FactStatus
@[legal_model] structure ReleaseFacts where
  debtor : FactStatus
  duringRestriction : FactStatus
  validSecurity : FactStatus
  applicantConsent : FactStatus
  fullPerformance : FactStatus

@[legal_model] def unitRule : LegalModel (UnitFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc-consumption-restrictions-2015" "最高人民法院关于限制被执行人高消费及有关消费的若干规定", "2015-07-06", .ordinary 3, "2"⟩,
                   quotation := "被执行人为单位的，被采取限制消费措施后，被执行人及其法定代表人、主要负责人、影响债务履行的直接责任人员、实际控制人不得实施前款规定的行为。因私消费以个人财产实施前款规定行为的，可以向执行法院提出申请。执行法院审查属实的，应予准许。" }
     methods := [.literal]
     conclusion := "一般限制、关联人员申请可能及审查属实时应予准许。"
     scopeNote := "一般限制和单次许可并列；其他独立限制措施另议。"
     externalFacts := ["单位、措施、身份、行为、因私、个人财产、申请与法院审查。"] },
   fun f => let base := f.unitDebtor.and (f.measure.and f.listedActivity)
            let personal := base.and ((associatedActor f.actor).and (f.privatePurpose.and f.personalProperty))
            (base.and (coveredActor f.actor), personal, personal.and (f.application.and f.verified))⟩
@[legal_model] def associatedRoles : LegalModel (List AssociatedPerson) :=
  ⟨unitRule.reading, [.legalRepresentative, .principalResponsible, .directlyResponsible, .actualController]⟩
@[legal_model] def associatedRolesMapping : LegalModel.EnumerationMapping associatedRoles :=
  LegalModel.EnumerationMapping.ofAtoms [
    ("法定代表人", .legalRepresentative), ("主要负责人", .principalResponsible),
    ("影响债务履行的直接责任人员", .directlyResponsible), ("实际控制人", .actualController)]
@[legal_model] def coveredActors : LegalModel (List Actor) :=
  ⟨unitRule.reading, [.unit, .associated .legalRepresentative, .associated .principalResponsible,
    .associated .directlyResponsible, .associated .actualController]⟩
@[legal_model] def coveredActorsMapping : LegalModel.EnumerationMapping coveredActors :=
  LegalModel.EnumerationMapping.ofEntries [
    ("被执行人", [.unit]), ("法定代表人", [.associated .legalRepresentative]),
    ("主要负责人", [.associated .principalResponsible]),
    ("影响债务履行的直接责任人员", [.associated .directlyResponsible]),
    ("实际控制人", [.associated .actualController])]
@[legal_model] def roleNamesModel : LegalModel (AssociatedPerson → String) :=
  ⟨unitRule.reading, roleName⟩
@[legal_model] def necessaryRule : LegalModel (NecessaryFacts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc-consumption-restrictions-2015" "最高人民法院关于限制被执行人高消费及有关消费的若干规定", "2015-07-06", .ordinary 8, "1"⟩,
                   quotation := "被限制消费的被执行人因生活或者经营必需而进行本规定禁止的消费活动的，应当向人民法院提出申请，获批准后方可进行。" }
     methods := [.literal]
     conclusion := "申请义务及申请并事先获批条件。"
     scopeNote := "不推定关联人员为被执行人或申请必获批准。"
     externalFacts := ["主体、必要性、活动、申请、批准及先后。"] },
   fun f => let scope := f.restrictedDebtor.and (f.necessary.and f.prohibitedActivity)
            (scope, scope.and (f.application.and f.approvalBefore))⟩
@[legal_model] def releaseRule : LegalModel (ReleaseFacts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc-consumption-restrictions-2015" "最高人民法院关于限制被执行人高消费及有关消费的若干规定", "2015-07-06", .ordinary 9, "1"⟩,
                   quotation := "在限制消费期间，被执行人提供确实有效的担保或者经申请执行人同意的，人民法院可以解除限制消费令；被执行人履行完毕生效法律文书确定的义务的，人民法院应当在本规定第六条通知或者公告的范围内及时以通知或者公告解除限制消费令。" }
     methods := [.literal]
     conclusion := "裁量解除依据及履行完毕后的及时解除义务。"
     scopeNote := "裁量资格不等于实际解除；履行完毕分句不增设限制期间要件；通知公告范围另查。"
     supporting := [{ source := { provision := ⟨.pending "spc-consumption-restrictions-2015" "最高人民法院关于限制被执行人高消费及有关消费的若干规定", "2015-07-06", .ordinary 6, "1"⟩, quotation := "人民法院决定采取限制消费措施的，可以根据案件需要和被执行人的情况向有义务协助调查、执行的单位送达协助执行通知书，也可以在相关媒体上进行公告。" }, role := .relatedProvision, scopeNote := "第九条引用的通知公告范围。" }]
     externalFacts := ["被执行人、期间、有效担保、同意和全部履行。"] },
   fun f => (f.debtor.and (f.duringRestriction.and (f.validSecurity.or f.applicantConsent)),
     f.debtor.and f.fullPerformance)⟩
@[legal_model] def combined : LegalModel (UnitFacts → NecessaryFacts → ReleaseFacts →
    (FactStatus × FactStatus × FactStatus) × (FactStatus × FactStatus) × (FactStatus × FactStatus)) :=
  ⟨{ source := unitRule.reading.source
     methods := [.literal]
     conclusion := "并列判断限制、单次许可、必要消费和解除。"
     scopeNote := "各组事实独立，不假定主体相同或先后关系。"
     supporting := [{ source := necessaryRule.reading.source, role := .relatedProvision, scopeNote := "第八条。" },
       { source := releaseRule.reading.source, role := .relatedProvision, scopeNote := "第九条。" }]
     externalFacts := ["各规则事实独立认定。"] },
   fun u n r => (unitRule.expected u, necessaryRule.expected n, releaseRule.expected r)⟩

/-- Complete actor classification: outside the enumerated group differs from unknown. -/
theorem actor_classification (a : Actor) :
    coveredActor a = (match a with
      | .unit | .associated _ => .established
      | .other => .negated
      | .unknown => .undetermined) ∧
    associatedActor a = (match a with
      | .associated _ => .established
      | .unit | .other => .negated
      | .unknown => .undetermined) := by
  cases a <;> exact ⟨rfl, rfl⟩

/-- Public outputs use the actor classification on the entire input domain. -/
theorem unit_outputs_by_actor (u : UnitFacts) :
    unitRule.expected u =
      ( (u.unitDebtor.and (u.measure.and u.listedActivity)).and
          (match u.actor with
           | .unit | .associated _ => FactStatus.established
           | .other => FactStatus.negated
           | .unknown => FactStatus.undetermined),
        (u.unitDebtor.and (u.measure.and u.listedActivity)).and
          ((match u.actor with
            | .associated _ => FactStatus.established
            | .unit | .other => FactStatus.negated
            | .unknown => FactStatus.undetermined).and (u.privatePurpose.and u.personalProperty)),
        ((u.unitDebtor.and (u.measure.and u.listedActivity)).and
          ((match u.actor with
            | .associated _ => FactStatus.established
            | .unit | .other => FactStatus.negated
            | .unknown => FactStatus.undetermined).and (u.privatePurpose.and u.personalProperty))).and
          (u.application.and u.verified)) := by
  cases h : u.actor <;> simp [unitRule, coveredActor, associatedActor, h]

/-- Each component is specified independently for all three-valued inputs. -/
theorem combined_spec (u : UnitFacts) (n : NecessaryFacts) (r : ReleaseFacts) :
    (combined.expected u n r).1.1 =
      (u.unitDebtor.and (u.measure.and u.listedActivity)).and (coveredActor u.actor) := by rfl

theorem personal_application_spec (u : UnitFacts) (n : NecessaryFacts) (r : ReleaseFacts) :
    (combined.expected u n r).1.2.1 =
      (u.unitDebtor.and (u.measure.and u.listedActivity)).and
        ((associatedActor u.actor).and (u.privatePurpose.and u.personalProperty)) := by rfl

theorem personal_permission_spec (u : UnitFacts) (n : NecessaryFacts) (r : ReleaseFacts) :
    (combined.expected u n r).1.2.2 =
      ((u.unitDebtor.and (u.measure.and u.listedActivity)).and
        ((associatedActor u.actor).and (u.privatePurpose.and u.personalProperty))).and
          (u.application.and u.verified) := by rfl

theorem necessary_application_spec (u : UnitFacts) (n : NecessaryFacts) (r : ReleaseFacts) :
    (combined.expected u n r).2.1.1 = n.restrictedDebtor.and (n.necessary.and n.prohibitedActivity) := by rfl

theorem necessary_approved_spec (u : UnitFacts) (n : NecessaryFacts) (r : ReleaseFacts) :
    (combined.expected u n r).2.1.2 =
      (n.restrictedDebtor.and (n.necessary.and n.prohibitedActivity)).and
        (n.application.and n.approvalBefore) := by rfl

theorem discretionary_release_spec (u : UnitFacts) (n : NecessaryFacts) (r : ReleaseFacts) :
    (combined.expected u n r).2.2.1 =
      r.debtor.and (r.duringRestriction.and (r.validSecurity.or r.applicantConsent)) := by rfl

theorem mandatory_release_spec (u : UnitFacts) (n : NecessaryFacts) (r : ReleaseFacts) :
    (combined.expected u n r).2.2.2 = r.debtor.and r.fullPerformance := by rfl

example (role : AssociatedPerson) : coveredActor (.associated role) = .established ∧
    associatedActor (.associated role) = .established := by cases role <;> decide
example : roleName .legalRepresentative = "法定代表人" ∧
    roleName .principalResponsible = "主要负责人" ∧
    roleName .directlyResponsible = "影响债务履行的直接责任人员" ∧
    roleName .actualController = "实际控制人" := by decide
example : coveredActor .unit = .established ∧ associatedActor .unit = .negated ∧
    coveredActor .unknown = .undetermined := by decide
example : (unitRule.expected ⟨.established, .established, .associated .actualController,
    .established, .established, .undetermined, .established, .established⟩).2.2 = .undetermined := by decide
example : releaseRule.expected ⟨.established, .established, .established, .negated, .negated⟩ =
    (.established, .negated) := by decide
example : releaseRule.expected ⟨.established, .established, .negated, .established, .established⟩ =
    (.established, .established) := by decide
example : necessaryRule.expected ⟨.established, .established, .established, .established, .negated⟩ =
    (.established, .negated) := by decide

/-- Exact source binding, including edition, legal identity, location and quotation. -/
theorem exact_sources :
  unitRule.reading.source.provision = ⟨.pending "spc-consumption-restrictions-2015" "最高人民法院关于限制被执行人高消费及有关消费的若干规定", "2015-07-06", .ordinary 3, "2"⟩ ∧
  unitRule.reading.source.quotation = "被执行人为单位的，被采取限制消费措施后，被执行人及其法定代表人、主要负责人、影响债务履行的直接责任人员、实际控制人不得实施前款规定的行为。因私消费以个人财产实施前款规定行为的，可以向执行法院提出申请。执行法院审查属实的，应予准许。" ∧
  necessaryRule.reading.source.provision = ⟨.pending "spc-consumption-restrictions-2015" "最高人民法院关于限制被执行人高消费及有关消费的若干规定", "2015-07-06", .ordinary 8, "1"⟩ ∧
  necessaryRule.reading.source.quotation = "被限制消费的被执行人因生活或者经营必需而进行本规定禁止的消费活动的，应当向人民法院提出申请，获批准后方可进行。" ∧
  releaseRule.reading.source.provision = ⟨.pending "spc-consumption-restrictions-2015" "最高人民法院关于限制被执行人高消费及有关消费的若干规定", "2015-07-06", .ordinary 9, "1"⟩ ∧
  releaseRule.reading.source.quotation = "在限制消费期间，被执行人提供确实有效的担保或者经申请执行人同意的，人民法院可以解除限制消费令；被执行人履行完毕生效法律文书确定的义务的，人民法院应当在本规定第六条通知或者公告的范围内及时以通知或者公告解除限制消费令。" := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem supporting_source_exact :
    releaseRule.reading.supporting = [{ source := { provision := ⟨.pending "spc-consumption-restrictions-2015" "最高人民法院关于限制被执行人高消费及有关消费的若干规定", "2015-07-06", .ordinary 6, "1"⟩, quotation := "人民法院决定采取限制消费措施的，可以根据案件需要和被执行人的情况向有义务协助调查、执行的单位送达协助执行通知书，也可以在相关媒体上进行公告。" }, role := .relatedProvision, scopeNote := "第九条引用的通知公告范围。" }] := by rfl

theorem combined_sources_exact :
    combined.reading.source = unitRule.reading.source ∧
    combined.reading.supporting = [{ source := necessaryRule.reading.source, role := .relatedProvision, scopeNote := "第八条。" },
      { source := releaseRule.reading.source, role := .relatedProvision, scopeNote := "第九条。" }] := by exact ⟨rfl, rfl⟩

end CnLaw.Semantics.Procedural.CivilProcedure.ConsumptionRestrictions
