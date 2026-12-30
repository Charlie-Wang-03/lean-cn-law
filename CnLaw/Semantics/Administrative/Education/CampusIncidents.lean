import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 教育法第72、73、83条 校园秩序、财产和教育设施危险
2021-04-29 第三次修正，2021-04-30 施行，2026-12-29 核对教育部公布文本。
https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html

同一事件内分别核对行为人、直接责任人员、受侵害者和财产归属。未查明与明确排除分开。
只判定所问责任的条件，不从损失金额直接推出治安处罚或特定罪名。例子均为合成事实。
-/

namespace CnLaw.Semantics.Administrative.Education.CampusIncidents
open CnLaw CnLaw.Organization

/-! ## 第72条第一款 行为与后果的联系 -/

@[legal_source] def disruptionText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 72) "1"
    "结伙斗殴、寻衅滋事，扰乱学校及其他教育机构教育教学秩序或者破坏校舍、场地及其他财产的，由公安机关给予治安管理处罚；构成犯罪的，依法追究刑事责任。"

@[legal_model] structure Incident where
  groupFight : FactStatus
  pickingQuarrels : FactStatus
  disruptedTeaching : FactStatus
  damagedPremises : FactStatus
  damagedGrounds : FactStatus
  damagedOtherProperty : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def listedIncident : LegalModel (Incident → FactStatus) :=
  ⟨{ source := disruptionText, methods := [.literal]
     conclusion := "核查结伙斗殴或寻衅滋事，扰乱教育教学秩序或者破坏校舍、场地及其他财产的情形。"
     scopeNote := "只回答列明行为与所列后果相结合的情形，不就单独毁损财物的其他责任作否定判断。"
     assumptions := ["后果逐一限定为同一事件中该行为所致，财产属于学校或其他教育机构。"]
     externalFacts := ["行为归属、教育教学秩序受扰以及校舍、场地、其他财产的破坏事实。"] },
    fun i => (i.groupFight.or i.pickingQuarrels).and (i.disruptedTeaching.or
      (i.damagedPremises.or (i.damagedGrounds.or i.damagedOtherProperty)))⟩

theorem incident_iff (i : Incident) :
    (listedIncident.expected i = .established ↔
      (i.groupFight = .established ∨ i.pickingQuarrels = .established) ∧
      (i.disruptedTeaching = .established ∨ i.damagedPremises = .established ∨
       i.damagedGrounds = .established ∨ i.damagedOtherProperty = .established)) ∧
    (listedIncident.expected i = .negated ↔
      (i.groupFight = .negated ∧ i.pickingQuarrels = .negated) ∨
      i.disruptedTeaching = .negated ∧ i.damagedPremises = .negated ∧
        i.damagedGrounds = .negated ∧ i.damagedOtherProperty = .negated) := by
  simp only [listedIncident, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] def incidentConsequences :
    LegalModel (Incident → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := disruptionText, methods := [.literal]
     conclusion := "分别核查公安机关给予治安管理处罚及构成犯罪时依法追究刑事责任的条件。"
     scopeNote := "治安处罚的其他法定适用条件和犯罪构成外核，不判断并处、移送或量罚。"
     assumptions := ["两项外部评价分别针对同一行为人的该次行为。"]
     externalFacts := ["治安处罚其余适用条件、该行为是否构成犯罪。"] },
    fun i police crime => ((listedIncident.expected i).and police, (listedIncident.expected i).and crime)⟩

theorem incident_consequences_iff (i : Incident) (p c : FactStatus) :
    ((incidentConsequences.expected i p c).1 = .established ↔
      listedIncident.expected i = .established ∧ p = .established) ∧
    ((incidentConsequences.expected i p c).2 = .established ↔
      listedIncident.expected i = .established ∧ c = .established) ∧
    ((incidentConsequences.expected i p c).1 = .negated ↔
      listedIncident.expected i = .negated ∨ p = .negated) ∧
    ((incidentConsequences.expected i p c).2 = .negated ↔
      listedIncident.expected i = .negated ∨ c = .negated) :=
  ⟨FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_established_iff _ _,
   FactStatus.and_eq_negated_iff _ _, FactStatus.and_eq_negated_iff _ _⟩

/-! ## 第72条第二款 侵占教育机构财产 -/

@[legal_model] structure Occupation where
  schoolOrEducationalInstitution : FactStatus
  premisesOccupied : FactStatus
  groundsOccupied : FactStatus
  otherPropertyOccupied : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def occupationLiability : LegalModel (Occupation → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 72) "2"
       "侵占学校及其他教育机构的校舍、场地及其他财产的，依法承担民事责任。"
     methods := [.literal]
     conclusion := "侵占学校或其他教育机构的校舍、场地或其他财产，依法承担民事责任。"
     scopeNote := "本款不以第一款的结伙斗殴、寻衅滋事等为条件，不另加入第83条的损失、损害条件。"
     assumptions := ["分别核查同一行为人对该机构相应财产的侵占，单有破坏不能代替侵占认定。"]
     externalFacts := ["机构性质、财产归属及三类财产上是否构成侵占。"] },
    fun f => f.schoolOrEducationalInstitution.and
      (f.premisesOccupied.or (f.groundsOccupied.or f.otherPropertyOccupied))⟩

theorem occupation_iff (f : Occupation) :
    (occupationLiability.expected f = .established ↔ f.schoolOrEducationalInstitution = .established ∧
      (f.premisesOccupied = .established ∨ f.groundsOccupied = .established ∨
       f.otherPropertyOccupied = .established)) ∧
    (occupationLiability.expected f = .negated ↔ f.schoolOrEducationalInstitution = .negated ∨
      f.premisesOccupied = .negated ∧ f.groundsOccupied = .negated ∧ f.otherPropertyOccupied = .negated) := by
  simp only [occupationLiability, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

/-! ## 第73条 一人一处危险核对，不能跨设施拼接要件 -/

@[legal_source] def dangerText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 73) "1"
    "明知校舍或者教育教学设施有危险，而不采取措施，造成人员伤亡或者重大财产损失的，对直接负责的主管人员和其他直接责任人员，依法追究刑事责任。"

/-- 每行限一名人员、同一处校舍或教育教学设施的同一项危险。 -/
@[legal_model] structure Hazard where
  knownDanger : FactStatus
  noMeasures : FactStatus
  causedCasualties : FactStatus
  causedMajorPropertyLoss : FactStatus
  directlyResponsibleSupervisor : FactStatus
  otherDirectlyLiablePerson : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def dangerConditions : LegalModel (Hazard → FactStatus) :=
  ⟨{ source := dangerText, methods := [.literal]
     conclusion := "明知危险而未采取措施，造成人员伤亡或重大财产损失，逐人核对直接负责的主管人员和其他直接责任人员。"
     scopeNote := "只核本条明列的事实与身份，不能据此直接确定具体罪名。"
     assumptions := ["每项后果均须归因于该人对该处危险的不作为。具体危险、明知和责任须逐行核实。"]
     externalFacts := ["危险及明知、不采取措施、两类后果及因果关系、该人直接责任的认定。"] },
    fun h => (h.knownDanger.and h.noMeasures).and
      ((h.causedCasualties.or h.causedMajorPropertyLoss).and
       (h.directlyResponsibleSupervisor.or h.otherDirectlyLiablePerson))⟩

theorem danger_iff (h : Hazard) :
    (dangerConditions.expected h = .established ↔
      (h.knownDanger = .established ∧ h.noMeasures = .established) ∧
      (h.causedCasualties = .established ∨ h.causedMajorPropertyLoss = .established) ∧
      (h.directlyResponsibleSupervisor = .established ∨ h.otherDirectlyLiablePerson = .established)) ∧
    (dangerConditions.expected h = .negated ↔
      (h.knownDanger = .negated ∨ h.noMeasures = .negated) ∨
      (h.causedCasualties = .negated ∧ h.causedMajorPropertyLoss = .negated) ∨
      h.directlyResponsibleSupervisor = .negated ∧ h.otherDirectlyLiablePerson = .negated) := by
  simp only [dangerConditions, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] def criminalLiability : LegalModel (Hazard → FactStatus → FactStatus) :=
  ⟨{ source := dangerText, methods := [.literal]
     conclusion := "本条明列条件具备并已确认符合有关刑法规范的犯罪构成，依法追究刑事责任。"
     scopeNote := "只核本条所指刑事责任路径。未及时报告等其他入罪路径另核，不决定程序上的移送。"
     assumptions := ["本案该人符合的犯罪构成与所核不作为及结果相对应。"]
     externalFacts := ["具体刑法条文对应的犯罪构成，不能将重大财产损失直接折算成重大伤亡事故。"] },
    fun h crime => (dangerConditions.expected h).and crime⟩

theorem criminal_conditions_iff (h : Hazard) (crime : FactStatus) :
    (criminalLiability.expected h crime = .established ↔
      dangerConditions.expected h = .established ∧ crime = .established) ∧
    (criminalLiability.expected h crime = .negated ↔
      dangerConditions.expected h = .negated ∨ crime = .negated) :=
  ⟨FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_negated_iff _ _⟩

theorem property_loss_alone (crime : FactStatus) :
    let h : Hazard := ⟨.established, .established, .negated, .established,
                       .established, .negated⟩
    dangerConditions.expected h = .established ∧ criminalLiability.expected h crime = crime := by
  cases crime <;> exact ⟨rfl, rfl⟩

@[legal_model] def anyHazard : LegalModel (FactStatus → List Hazard → FactStatus) :=
  ⟨{ source := dangerText, methods := [.literal]
     conclusion := "同一人所涉多处危险，至少一行满足第73条的明列条件才可确认命中。"
     scopeNote := "仅汇总本条明列事实与责任身份。先逐行核对，完整性只限制能否整体排除。"
     assumptions := ["每行自成一项危险记录，不跨行借用证据。完整性指核查范围已穷尽。"]
     externalFacts := ["本案危险清单是否完整以及各行事实。"] },
    fun complete rows => (FactStatus.any (rows.map dangerConditions.expected)).or
      (if complete = .established then .negated else .undetermined)⟩

theorem one_record_required (complete : FactStatus) (rows : List Hazard) :
    anyHazard.expected complete rows = .established ↔
      ∃ h ∈ rows, dangerConditions.expected h = .established := by
  cases complete <;>
    simp [anyHazard, FactStatus.or_eq_established_iff, FactStatus.any_eq_established_iff]

theorem exclusion_requires_complete (complete : FactStatus) (rows : List Hazard) :
    anyHazard.expected complete rows = .negated ↔
      (∀ h ∈ rows, dangerConditions.expected h = .negated) ∧ complete = .established := by
  cases complete <;>
    simp [anyHazard, FactStatus.or_eq_negated_iff, FactStatus.any_eq_negated_iff]

theorem unconfirmed_inventory (complete : FactStatus) (rows : List Hazard)
    (hc : complete ≠ .established) (hr : ∀ h ∈ rows, dangerConditions.expected h ≠ .established) :
    anyHazard.expected complete rows = .undetermined := by
  rw [FactStatus.eq_undetermined_iff_of_established_negated
    (one_record_required complete rows) (exclusion_requires_complete complete rows)]
  exact ⟨fun ⟨h, hm, he⟩ => hr h hm he, fun h => hc h.2⟩

theorem separate_sites (a b : Hazard) (ha : a.noMeasures = .negated) (hb : b.knownDanger = .negated) :
    anyHazard.expected .established [a, b] = .negated := by
  rw [exclusion_requires_complete]
  have h₁ := (danger_iff a).2.mpr (Or.inl (Or.inr ha))
  have h₂ := (danger_iff b).2.mpr (Or.inl (Or.inl hb))
  simp [h₁, h₂]

/-! ## 第83条 侵犯合法权益的一般民事责任 -/

@[legal_model] structure Infringement where
  teacher : FactStatus
  learner : FactStatus
  schoolOrEducationalInstitution : FactStatus
  violatedEducationLaw : FactStatus
  lawfulInterestsInfringed : FactStatus
  causedLossOrHarm : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def civilLiability : LegalModel (Infringement → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 83) "1"
       "违反本法规定，侵犯教师、受教育者、学校或者其他教育机构的合法权益，造成损失、损害的，应当依法承担民事责任。"
     methods := [.literal]
     conclusion := "违反教育法，侵犯教师、受教育者、学校或其他教育机构的合法权益，造成损失、损害的，依法承担民事责任。"
     scopeNote := "只核本条规定的责任条件，不计算赔偿额或排除其他民事依据。"
     assumptions := ["三种身份核对同一受侵害方。违反本法、侵权、由此造成的损失损害均属同一事项。"]
     externalFacts := ["受侵害方身份、违反教育法的具体规定、合法权益受侵害和损害因果关系。"] },
    fun f => (f.teacher.or (f.learner.or f.schoolOrEducationalInstitution)).and
      (f.violatedEducationLaw.and (f.lawfulInterestsInfringed.and f.causedLossOrHarm))⟩

theorem civil_liability_iff (f : Infringement) :
    (civilLiability.expected f = .established ↔
      (f.teacher = .established ∨ f.learner = .established ∨ f.schoolOrEducationalInstitution = .established) ∧
      f.violatedEducationLaw = .established ∧ f.lawfulInterestsInfringed = .established ∧
      f.causedLossOrHarm = .established) ∧
    (civilLiability.expected f = .negated ↔
      (f.teacher = .negated ∧ f.learner = .negated ∧ f.schoolOrEducationalInstitution = .negated) ∨
      f.violatedEducationLaw = .negated ∨ f.lawfulInterestsInfringed = .negated ∨
      f.causedLossOrHarm = .negated) := by
  simp only [civilLiability, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

theorem occupation_and_harm (loss : FactStatus) :
    occupationLiability.expected ⟨.established, .negated, .established, .negated⟩ = .established ∧
    civilLiability.expected ⟨.negated, .negated, .established, .established, .established, loss⟩ = loss := by
  cases loss <;> exact ⟨rfl, rfl⟩

theorem incident_sources :
    let item (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_04_024", "2021-04-30", ArticleId.ordinary n, p⟩
    [listedIncident.reading.source.provision, incidentConsequences.reading.source.provision,
     occupationLiability.reading.source.provision, dangerConditions.reading.source.provision,
     criminalLiability.reading.source.provision, anyHazard.reading.source.provision,
     civilLiability.reading.source.provision] =
    [item 72 "1", item 72 "1", item 72 "2", item 73 "1", item 73 "1", item 73 "1", item 83 "1"] := by rfl

example :
    anyHazard.expected .undetermined [] = .undetermined ∧
    anyHazard.expected .established [] = .negated := by decide

end CnLaw.Semantics.Administrative.Education.CampusIncidents
