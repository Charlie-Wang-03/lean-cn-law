import CnLaw.Semantics.Economic.Tourism.TravellerProtection
import CnLaw.Semantics.Economic.Tourism.SafetyResponse

/-!
# 《中华人民共和国旅游法》第55条报告与第99条责任
2018-10-26 第二次修正并施行。每次限适用该版本的同一经营活动、旅游者和报告事项。
https://zwgk.mct.gov.cn/zfxxgkml/zcfg/fl/202105/t20210526_924763.html
-/
namespace CnLaw.Semantics.Tourism.BorderReporting
open CnLaw CnLaw.Organization

/-- 同一方向的组织、接待和旅游者事实。发现按具体事由分别认定。 -/
@[legal_model] structure Journey where
  organizes : FactStatus
  receives : FactStatus
  traveller : FactStatus
  unlawfulActivity : FactStatus
  foundActivity : FactStatus
  illegalStay : FactStatus
  foundStay : FactStatus
  withGroup : FactStatus
  unauthorizedSplit : FactStatus
  foundSplit : FactStatus
  unauthorizedExit : FactStatus
  foundExit : FactStatus

@[legal_model] structure ReportCase where
  agency : FactStatus
  operatorStatus : FactStatus
  outbound : Journey
  inbound : Journey
  policeTimely : FactStatus
  tourismTimely : FactStatus
  missionTimely : FactStatus

@[legal_source] def art55 : LawSource.SourceText :=
  ScenicEntry.family.source .v2018 55 "1"
    "旅游经营者组织、接待出入境旅游，发现旅游者从事违法活动或者有违反本法第十六条规定情形的，应当及时向公安机关、旅游主管部门或者我国驻外机构报告。"

/-- 第16条内层按已确定方向取行为要件，旅游者身份在外层另核。
分团和脱团各自与发现事实配对，避免用发现另一行为的证据补足本项。 -/
@[legal_model] def grounds : LegalModel (Journey → Journey → FactStatus) :=
  ⟨{ source := art55
     methods := [.literal]
     conclusion := "出境或入境任一方向中，组织或接待与发现法定事由须对应。"
     scopeNote := "出境查境外非法滞留，入境查境内非法滞留。随团指随团出境或入境。"
     externalFacts := ["组织、接待、旅游者身份、违法活动、非法滞留、随团及擅自分团或脱团、对应发现。"] },
   fun out inc =>
     let check := fun (j : Journey) (acts : FactStatus × FactStatus) =>
       ((j.organizes.or j.receives).and j.traveller).and
         ((j.unlawfulActivity.and j.foundActivity).or (acts.1.or acts.2))
     (check out (TravellerProtection.outbound.expected .established
       (out.illegalStay.and out.foundStay) out.withGroup
       (out.unauthorizedSplit.and out.foundSplit) (out.unauthorizedExit.and out.foundExit))).or
     (check inc (TravellerProtection.inbound.expected .established
       (inc.illegalStay.and inc.foundStay) inc.withGroup
       (inc.unauthorizedSplit.and inc.foundSplit) (inc.unauthorizedExit.and inc.foundExit)))⟩

@[legal_model] structure ReportCheck where
  due : FactStatus
  timely : FactStatus
  breach : FactStatus
  deriving DecidableEq

@[legal_model] def reporting : LegalModel (ReportCase → ReportCheck) :=
  ⟨{ source := art55
     methods := [.literal]
     conclusion := "经营者负有义务且三个渠道均未及时报告时，未履行成立。"
     scopeNote := "各渠道独立核实向该机关及时报告本事项的事实，不设统一小时数。"
     externalFacts := ["旅行社身份、旅游经营者身份、出入境事由、向公安机关、旅游主管部门或我国驻外机构及时报告。"] },
   fun c =>
     let due := (c.agency.or c.operatorStatus).and (grounds.expected c.outbound c.inbound)
     let timely := c.policeTimely.or (c.tourismTimely.or c.missionTimely)
     ⟨due, timely, due.and timely.not⟩⟩

/-- 两个方向均对照原始事实。明确排除任一必要事实即排除该路径。 -/
theorem border_grounds (o i : Journey) :
    let route := fun (j : Journey) =>
      ((j.organizes.or j.receives).and j.traveller).and
        ((j.unlawfulActivity.and j.foundActivity).or
          ((j.illegalStay.and j.foundStay).or
            (j.withGroup.and ((j.unauthorizedSplit.and j.foundSplit).or
              (j.unauthorizedExit.and j.foundExit)))))
    grounds.expected o i = (route o).or (route i) := by
  rfl

theorem border_reporting (c : ReportCase) :
    let g := grounds.expected c.outbound c.inbound
    let r := reporting.expected c
    (r.due = .established ↔
      (c.agency = .established ∨ c.operatorStatus = .established) ∧ g = .established) ∧
    (r.due = .negated ↔ (c.agency = .negated ∧ c.operatorStatus = .negated) ∨ g = .negated) ∧
    (r.timely = .established ↔ c.policeTimely = .established ∨
      c.tourismTimely = .established ∨ c.missionTimely = .established) ∧
    (r.timely = .negated ↔ c.policeTimely = .negated ∧
      c.tourismTimely = .negated ∧ c.missionTimely = .negated) ∧
    (r.breach = .established ↔ r.due = .established ∧ r.timely = .negated) ∧
    (r.breach = .negated ↔ r.due = .negated ∨ r.timely = .established) := by
  simp only [reporting, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.not_eq_established_iff, iff_self, and_self]

/-- 针对特定人员、拟处罚机关和拟处罚额逐项核对。 -/
@[legal_model] structure Review where
  tourismAuthority : FactStatus
  serious : FactStatus
  responsibleSupervisor : FactStatus
  otherDirectlyResponsible : FactStatus
  guideCertificate : FactStatus
  agencyFen : Nat
  personFen : Nat

@[legal_model] structure Liability where
  agencyFine : FactStatus
  suspendBusinessOrRevokeLicence : FactStatus
  personFine : FactStatus
  withholdOrRevokeGuideCertificate : FactStatus
  matchesAuthority : FactStatus
  agencyAmountFits : FactStatus
  personAmountFits : FactStatus
  deriving DecidableEq

@[legal_model] def liability : LegalModel (ReportCase → Review → Liability) :=
  ⟨{ source := ScenicEntry.family.source .v2018 99 "1"
       "旅行社未履行本法第五十五条规定的报告义务的，由旅游主管部门处五千元以上五万元以下罚款；情节严重的，责令停业整顿或者吊销旅行社业务经营许可证；对直接负责的主管人员和其他直接责任人员，处二千元以上二万元以下罚款，并暂扣或者吊销导游证。"
     methods := [.literal]
     conclusion := "旅行社罚款，情节严重另择停业整顿或吊销许可。逐人核罚款和可执行的导游证措施。"
     scopeNote := "机关、金额分别核对，不改变责任成立条件。持证仅用于核实可供暂扣或吊销的对象。"
     externalFacts := ["旅行社未履行、严重情节、直接责任身份、本人导游证、拟处罚机关及两个拟罚金额（分）。"] },
   fun c v =>
     let base := c.agency.and (reporting.expected c).breach
     let person := base.and (v.responsibleSupervisor.or v.otherDirectlyResponsible)
     ⟨base, base.and v.serious, person, person.and v.guideCertificate,
       base.and v.tourismAuthority,
       base.and (.ofBool (500000 ≤ v.agencyFen && v.agencyFen ≤ 5000000)),
       person.and (.ofBool (200000 ≤ v.personFen && v.personFen ≤ 2000000))⟩⟩

theorem border_liability (c : ReportCase) (v : Review) :
    let a := c.agency.and (reporting.expected c).breach
    let p := a.and (v.responsibleSupervisor.or v.otherDirectlyResponsible)
    liability.expected c v =
      ⟨a, a.and v.serious, p, p.and v.guideCertificate, a.and v.tourismAuthority,
       if 500000 ≤ v.agencyFen ∧ v.agencyFen ≤ 5000000 then a else .negated,
       if 200000 ≤ v.personFen ∧ v.personFen ≤ 2000000 then p else .negated⟩ := by
  have bound (s : FactStatus) (l x u : Nat) :
      s.and (.ofBool (l ≤ x && x ≤ u)) =
        if l ≤ x ∧ x ≤ u then s else .negated := by
    by_cases h : l ≤ x <;> by_cases k : x ≤ u <;> simp [h, k, FactStatus.ofBool, FactStatus.and_established, FactStatus.and_negated]
  simp only [liability, bound]

/-- 独立展开第99条旅行社罚款的必要事实，不借用报告结论作前提。 -/
theorem border_agency_chain (c : ReportCase) (v : Review) :
    let g := grounds.expected c.outbound c.inbound
    let a := (liability.expected c v).agencyFine
    (a = .established ↔ c.agency = .established ∧ g = .established ∧
      c.policeTimely = .negated ∧ c.tourismTimely = .negated ∧ c.missionTimely = .negated) ∧
    (a = .negated ↔ c.agency = .negated ∨ g = .negated ∨ c.policeTimely = .established ∨
      c.tourismTimely = .established ∨ c.missionTimely = .established) := by
  simp only [liability, reporting, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.not_eq_established_iff]
  grind

/-- 将擅自脱团的发现事实、三个渠道的及时性与应急事项分别改变。 -/
theorem border_exit (found police tourism mission emergency accident : FactStatus) (v : Review) :
    let trip : Journey := ⟨.established, .negated, .established, .negated, .undetermined,
      .negated, .undetermined, .established, .negated, .undetermined, .established, found⟩
    let c : ReportCase := ⟨.established, .established, trip, {trip with organizes := .negated},
      police, tourism, mission⟩
    (reporting.expected c).due = found ∧
    (liability.expected c v).agencyFine = found.and (police.or (tourism.or mission)).not ∧
    (SafetyResponse.operatorResponse.expected .established emergency accident
      .undetermined .negated .undetermined).reportGap = emergency.or accident := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · cases found <;> rfl
  · simp only [liability, FactStatus.established_and]
    cases found <;> rfl
  · cases emergency <;> cases accident <;> rfl

/-- 境内游事故中即使缺少应急报告，且事先警示合格，也不能代入出入境条件。 -/
theorem border_domestic (j k : Journey) (v : Review) :
    let c : ReportCase := ⟨.established, .established,
      {j with organizes := .negated, receives := .negated},
      {k with organizes := .negated, receives := .negated}, .negated, .negated, .negated⟩
    SafetyResponse.safetyNotice.expected .established .established .established
      .negated .established = .established ∧
    (SafetyResponse.operatorResponse.expected .established .negated .established
      .undetermined .negated .undetermined).reportGap = .established ∧
    (reporting.expected c).due = .negated ∧ (liability.expected c v).agencyFine = .negated := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 对入境接待中发现境内非法滞留的散客，无须随团。已知经营者身份不替代旅行社身份。 -/
theorem border_reception (agency : FactStatus) (v : Review) :
    let trip : Journey := ⟨.negated, .established, .established, .negated, .undetermined,
      .established, .established, .negated, .negated, .undetermined, .negated, .undetermined⟩
    let c : ReportCase := ⟨agency, .established, {trip with receives := .negated}, trip,
      .negated, .negated, .negated⟩
    (reporting.expected c).breach = .established ∧
    (liability.expected c v).agencyFine = agency := by
  cases agency <;> exact ⟨rfl, rfl⟩

/-- 两个分量分别核对适用且拟采取了至少一个列明选项。并用是否合法另查。 -/
@[legal_model] def measures : LegalModel (ReportCase → Review → FactStatus → FactStatus →
    FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := liability.reading.source
     methods := [.literal]
     conclusion := "严重时责令停业整顿或者吊销旅行社业务经营许可证。对有导游证的责任人员并暂扣或者吊销导游证。"
     scopeNote := "只查选项覆盖，不替代裁量，不以个人证件处置替代罚款。"
     externalFacts := ["第99条责任事实、拟责令停业整顿、吊销经营许可、暂扣导游证、吊销导游证。"] },
   fun c v suspend revokeLicence withhold revokeGuide =>
     let r := liability.expected c v
     (r.suspendBusinessOrRevokeLicence.and (suspend.or revokeLicence),
      r.withholdOrRevokeGuideCertificate.and (withhold.or revokeGuide))⟩

theorem border_measures (c : ReportCase) (v : Review) (s l w g : FactStatus) :
    let a := c.agency.and (reporting.expected c).breach
    let p := a.and (v.responsibleSupervisor.or v.otherDirectlyResponsible)
    let m := measures.expected c v s l w g
    (m.1 = .established ↔ (a = .established ∧ v.serious = .established) ∧
      (s = .established ∨ l = .established)) ∧
    (m.1 = .negated ↔ (a = .negated ∨ v.serious = .negated) ∨
      (s = .negated ∧ l = .negated)) ∧
    (m.2 = .established ↔ (p = .established ∧ v.guideCertificate = .established) ∧
      (w = .established ∨ g = .established)) ∧
    (m.2 = .negated ↔ (p = .negated ∨ v.guideCertificate = .negated) ∨
      (w = .negated ∧ g = .negated)) := by
  simp only [measures, liability, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

/-- 原文中的条件、渠道和法律后果。两档罚款按受罚对象分别记录闭区间，单位为分。 -/
@[legal_model, legal_non_action] inductive ReportingElement where
  | operator | organizeOrReceive
  | discoveredActivity | discoveredArt16
  | timelyReport | police | tourismDepartment | missionAbroad
  | agencyBreach | imposingAuthority
  | agencyFine (lowerFen upperFen : Nat)
  | serious | suspendBusiness | revokeLicence
  | supervisor | otherResponsible
  | personalFine (lowerFen upperFen : Nat)
  | withholdCertificate | revokeCertificate
  deriving DecidableEq

@[legal_model] def art55Elements : LegalModel (List ReportingElement) :=
  reporting.withExpected [.operator, .organizeOrReceive, .discoveredActivity, .discoveredArt16,
    .timelyReport, .police, .tourismDepartment, .missionAbroad]
    (conclusion := "经营者组织或接待出入境旅游，发现两类事由之一，须及时向三个对象之一报告。")
    (scopeNote := "第55条第1款。事由与发现的对应见 grounds，履行判断见 reporting。")

@[legal_model] def art55Mapping : LegalModel.EnumerationMapping art55Elements :=
  art55Elements.mapEntries [
    ("旅游经营者", [.operator]),
    ("组织、接待出入境旅游，", [.organizeOrReceive]),
    ("发现旅游者从事违法活动", [.discoveredActivity]),
    ("或者有违反本法第十六条规定情形的，", [.discoveredArt16]),
    ("应当及时向公安机关、", [.timelyReport, .police]),
    ("旅游主管部门", [.tourismDepartment]),
    ("或者我国驻外机构报告。", [.missionAbroad])]

/-- 事项从“应当”起。主体与两项前提另核，再按原文语序还原词项边界。 -/
@[norm_projection] def art55Projection : LegalModel.EnumerationProjection art55Elements :=
  art55Mapping.statement .duty "旅游经营者"
    (prerequisites := ["组织、接待出入境旅游", "发现旅游者从事违法活动或者有违反本法第十六条规定情形"])
    (proceduralTiming := some "及时")
    (decode := fun text => art55Mapping.decodeChain
      ["旅游经营者", "组织、接待出入境旅游，", "发现旅游者从事违法活动",
       "或者有违反本法第十六条规定情形的，", "应当及时向公安机关、", "旅游主管部门"]
      ("旅游经营者组织、接待出入境旅游，发现旅游者从事违法活动或者有违反本法第十六条规定情形的，" ++ text ++ "。"))

@[legal_model] def art99Elements : LegalModel (List ReportingElement) :=
  liability.withExpected [.agencyBreach, .imposingAuthority, .agencyFine 500000 5000000,
    .serious, .suspendBusiness, .revokeLicence, .supervisor, .otherResponsible,
    .personalFine 200000 2000000, .withholdCertificate, .revokeCertificate]
    (conclusion := "旅游主管部门对未履行第55条义务的旅行社处罚，严重时另有机构措施。两类责任人员逐人核罚及证件措施。")
    (scopeNote := "第99条第1款。适用与金额见 liability，措施选项见 measures。")

@[legal_model] def art99Mapping : LegalModel.EnumerationMapping art99Elements :=
  art99Elements.mapEntries [
    ("旅行社未履行本法第五十五条规定的报告义务的，", [.agencyBreach]),
    ("由旅游主管部门", [.imposingAuthority]),
    ("处五千元以上五万元以下罚款；", [.agencyFine 500000 5000000]),
    ("情节严重的，", [.serious]),
    ("责令停业整顿", [.suspendBusiness]),
    ("或者吊销旅行社业务经营许可证；", [.revokeLicence]),
    ("对直接负责的主管人员", [.supervisor]),
    ("和其他直接责任人员，", [.otherResponsible]),
    ("处二千元以上二万元以下罚款，", [.personalFine 200000 2000000]),
    ("并暂扣", [.withholdCertificate]),
    ("或者吊销导游证。", [.revokeCertificate])]

/-- 事项从第一处“处”起。处罚机关由完整引文定位，抽取主体是旅行社。 -/
@[norm_projection] def art99Projection : LegalModel.EnumerationProjection art99Elements :=
  art99Mapping.statement .penalty "旅行社"
    (prerequisites := ["旅行社未履行本法第五十五条规定的报告义务"])
    (quantityConstraint := some "五千元以上五万元以下；直接责任人员二千元以上二万元以下")
    (decode := fun text => art99Mapping.decodeChain
      ["旅行社未履行本法第五十五条规定的报告义务的，", "由旅游主管部门",
       "处五千元以上五万元以下罚款；", "情节严重的，", "责令停业整顿", "或者吊销旅行社业务经营许可证；",
       "对直接负责的主管人员", "和其他直接责任人员，", "处二千元以上二万元以下罚款，", "并暂扣"]
      ("旅行社未履行本法第五十五条规定的报告义务的，由旅游主管部门" ++ text ++ "。"))

end CnLaw.Semantics.Tourism.BorderReporting
