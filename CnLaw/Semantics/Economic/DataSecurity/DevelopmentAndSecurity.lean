import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国数据安全法》第二章 数据安全与发展（第 13–20 条）

2021-09-01 施行版《数据安全法》第二章：统筹发展和安全、大数据战略、公共服务智能化、
标准体系、检测评估认证、数据交易管理制度、人才培养与国际合作前的国内促进措施。
-/

namespace CnLaw.Semantics.Economic.DataSecurity.DevelopmentAndSecurity
open CnLaw CnLaw.Organization

/-- 第13条：统筹发展和安全（双向促进的政策取向）。 -/
@[legal_model] structure Art13CoordinatedDevelopmentAndSecurityOutcome where
  /-- coordinatedPolicyEstablished -/
  coordinatedPolicyEstablished : FactStatus

@[legal_model] def art13CoordinatedDevelopmentAndSecurity :
    LegalModel (FactStatus → FactStatus → Art13CoordinatedDevelopmentAndSecurityOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 13 "1" "国家统筹发展和安全，坚持以数据开发利用和产业发展促进数据安全，以数据安全保障数据开发利用和产业发展。"
     methods := [.literal]
     conclusion := "国家统筹发展和安全，坚持以数据开发利用和产业发展促进数据安全，以数据安全保障数据开发利用和产业发展；两个方向的政策要求同时成立时，统筹发展和安全的政策取向成立。"
     scopeNote := "本条为方针条款，不设行为义务和罚则；两个方向均成立才构成完整的“统筹”，任一方向被否定则政策要求被否定。"
     externalFacts := ["是否以数据开发利用和产业发展来促进数据安全；是否以数据安全保障数据开发利用和产业发展。"] }, 
   fun developmentPromotesSecurity securitySafeguardsDevelopment => { coordinatedPolicyEstablished := (developmentPromotesSecurity).and (securitySafeguardsDevelopment) }⟩

theorem art13_coordinated_development_and_security_coordinated_policy_iff (a b : FactStatus) :
    (art13CoordinatedDevelopmentAndSecurity.expected a b).coordinatedPolicyEstablished = .established ↔
      (a = .established ∧ b = .established) := by
  cases a <;> cases b <;> decide

theorem art13_coordinated_development_and_security_coordinated_policy_negated_iff (a b : FactStatus) :
    (art13CoordinatedDevelopmentAndSecurity.expected a b).coordinatedPolicyEstablished = .negated ↔
      (a = .negated ∨ b = .negated) := by
  cases a <;> cases b <;> decide

theorem art13_coordinated_development_and_security_coordinated_policy_undetermined_iff (a b : FactStatus) :
    (art13CoordinatedDevelopmentAndSecurity.expected a b).coordinatedPolicyEstablished = .undetermined ↔
      (¬(a = .established ∧ b = .established) ∧ ¬(a = .negated ∨ b = .negated)) := by
  cases a <;> cases b <;> decide

/-- 第14条第1款：大数据战略、数据基础设施建设与创新应用。 -/
@[legal_model] structure Art14BigDataStrategyOutcome where
  /-- withinStateStrategyScope -/
  withinStateStrategyScope : FactStatus

@[legal_model] def art14BigDataStrategy :
    LegalModel (FactStatus → FactStatus → FactStatus → Art14BigDataStrategyOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 14 "1" "国家实施大数据战略，推进数据基础设施建设，鼓励和支持数据在各行业、各领域的创新应用。"
     methods := [.literal]
     conclusion := "国家实施大数据战略，推进数据基础设施建设，鼓励和支持数据在各行业、各领域的创新应用；属于三项措施之一即落入本条国家战略与促进措施范围。"
     scopeNote := "本条为政策促进条款，不设罚则；只用来识别国家促进措施的范围。"
     externalFacts := ["是否属于实施大数据战略；是否属于推进数据基础设施建设；是否属于鼓励支持数据创新应用。"] }, 
   fun implementsBigDataStrategy dataInfrastructure innovativeApplications => { withinStateStrategyScope := ((implementsBigDataStrategy).or (dataInfrastructure)).or (innovativeApplications) }⟩

theorem art14_big_data_strategy_strategy_scope_iff (a b c : FactStatus) :
    (art14BigDataStrategy.expected a b c).withinStateStrategyScope = .established ↔
      (a = .established ∨ b = .established ∨ c = .established) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art14_big_data_strategy_strategy_scope_negated_iff (a b c : FactStatus) :
    (art14BigDataStrategy.expected a b c).withinStateStrategyScope = .negated ↔
      (a = .negated ∧ b = .negated ∧ c = .negated) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art14_big_data_strategy_strategy_scope_undetermined_iff (a b c : FactStatus) :
    (art14BigDataStrategy.expected a b c).withinStateStrategyScope = .undetermined ↔
      (¬(a = .established ∨ b = .established ∨ c = .established) ∧ ¬(a = .negated ∧ b = .negated ∧ c = .negated)) := by
  cases a <;> cases b <;> cases c <;> decide

/-- 第14条第2款：省级以上政府数字经济规划义务。 -/
@[legal_model] structure Art14DigitalEconomyPlanningDutyOutcome where
  /-- dutyApplies -/
  dutyApplies : FactStatus
  /-- violated -/
  violated : FactStatus

@[legal_model] def art14DigitalEconomyPlanningDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Art14DigitalEconomyPlanningDutyOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 14 "2" "省级以上人民政府应当将数字经济发展纳入本级国民经济和社会发展规划，并根据需要制定数字经济发展规划。"
     methods := [.literal]
     conclusion := "省级以上人民政府应当将数字经济发展纳入本级国民经济和社会发展规划，并根据需要制定数字经济发展规划。属于省级以上政府时义务成立；未纳入规划，或确有需要却未制定规划时，违反成立。"
     scopeNote := "本条为政府规划义务条款；“根据需要”为裁量要件：只能在“确有需要”成立且未制定时认定违反，需要性未定时不认定违反。"
     externalFacts := ["是否省级以上人民政府；是否将数字经济发展纳入本级国民经济和社会发展规划；是否确有制定规划的需要；是否制定数字经济发展规划。"] }, 
   fun isProvincialOrHigherGovernment includesInEconomicSocialPlan needsDevelopmentPlan formulatesPlan => { dutyApplies := isProvincialOrHigherGovernment, violated := (isProvincialOrHigherGovernment).and (((includesInEconomicSocialPlan).not).or ((needsDevelopmentPlan).and ((formulatesPlan).not))) }⟩

theorem art14_digital_economy_planning_duty_duty_iff (a b c d : FactStatus) :
    (art14DigitalEconomyPlanningDuty.expected a b c d).dutyApplies = .established ↔
      a = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art14_digital_economy_planning_duty_duty_negated_iff (a b c d : FactStatus) :
    (art14DigitalEconomyPlanningDuty.expected a b c d).dutyApplies = .negated ↔
      a = .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art14_digital_economy_planning_duty_duty_undetermined_iff (a b c d : FactStatus) :
    (art14DigitalEconomyPlanningDuty.expected a b c d).dutyApplies = .undetermined ↔
      a = .undetermined := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art14_digital_economy_planning_duty_violation_iff (a b c d : FactStatus) :
    (art14DigitalEconomyPlanningDuty.expected a b c d).violated = .established ↔
      (a = .established ∧ (b = .negated ∨ (c = .established ∧ d = .negated))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art14_digital_economy_planning_duty_violation_negated_iff (a b c d : FactStatus) :
    (art14DigitalEconomyPlanningDuty.expected a b c d).violated = .negated ↔
      (a = .negated ∨ (b = .established ∧ (c = .negated ∨ d = .established))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art14_digital_economy_planning_duty_violation_undetermined_iff (a b c d : FactStatus) :
    (art14DigitalEconomyPlanningDuty.expected a b c d).violated = .undetermined ↔
      (¬(a = .established ∧ (b = .negated ∨ (c = .established ∧ d = .negated))) ∧ ¬(a = .negated ∨ (b = .established ∧ (c = .negated ∨ d = .established)))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- 第15条第1款第1句：国家支持公共服务智能化。 -/
@[legal_model] structure Art15SmartPublicServiceSupportOutcome where
  /-- withinStateSupportScope -/
  withinStateSupportScope : FactStatus

@[legal_model] def art15SmartPublicServiceSupport :
    LegalModel (FactStatus → Art15SmartPublicServiceSupportOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 15 "1" "国家支持开发利用数据提升公共服务的智能化水平。提供智能化公共服务，应当充分考虑老年人、残疾人的需求，避免对老年人、残疾人的日常生活造成障碍。"
     methods := [.literal]
     conclusion := "国家支持开发利用数据提升公共服务的智能化水平；该活动属于国家支持范围。"
     scopeNote := "本条为政策支持条款，不设罚则。"
     externalFacts := ["是否属于开发利用数据提升公共服务智能化水平。"] }, 
   fun publicServiceIntelligence => { withinStateSupportScope := publicServiceIntelligence }⟩

theorem art15_smart_public_service_support_support_scope_iff (a : FactStatus) :
    (art15SmartPublicServiceSupport.expected a).withinStateSupportScope = .established ↔
      a = .established := by
  cases a <;> decide

theorem art15_smart_public_service_support_support_scope_negated_iff (a : FactStatus) :
    (art15SmartPublicServiceSupport.expected a).withinStateSupportScope = .negated ↔
      a = .negated := by
  cases a <;> decide

theorem art15_smart_public_service_support_support_scope_undetermined_iff (a : FactStatus) :
    (art15SmartPublicServiceSupport.expected a).withinStateSupportScope = .undetermined ↔
      a = .undetermined := by
  cases a <;> decide

/-- 第15条第1款第2句：智能化公共服务的适老助残义务（与第1句同属第15条第1款）。 -/
@[legal_model] structure Art15AccessibilityDutyOutcome where
  /-- dutyApplies -/
  dutyApplies : FactStatus
  /-- violated -/
  violated : FactStatus

@[legal_model] def art15AccessibilityDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → Art15AccessibilityDutyOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 15 "1" "提供智能化公共服务，应当充分考虑老年人、残疾人的需求，避免对老年人、残疾人的日常生活造成障碍。"
     methods := [.literal]
     conclusion := "提供智能化公共服务，应当充分考虑老年人、残疾人的需求，避免对老年人、残疾人的日常生活造成障碍。提供智能化公共服务时义务成立；未充分考虑或未避免障碍的，违反成立。"
     scopeNote := "本条为无障碍义务条款，不设独立罚则；义务主体为提供智能化公共服务的组织。"
     externalFacts := ["是否提供智能化公共服务；是否充分考虑老年人、残疾人需求；是否避免对老年人、残疾人日常生活造成障碍。"] }, 
   fun providesSmartPublicServices considersElderlyAndDisabilityNeeds avoidsObstaclesToDailyLife => { dutyApplies := providesSmartPublicServices, violated := (providesSmartPublicServices).and (((considersElderlyAndDisabilityNeeds).and (avoidsObstaclesToDailyLife)).not) }⟩

theorem art15_accessibility_duty_duty_iff (a b c : FactStatus) :
    (art15AccessibilityDuty.expected a b c).dutyApplies = .established ↔
      a = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem art15_accessibility_duty_duty_negated_iff (a b c : FactStatus) :
    (art15AccessibilityDuty.expected a b c).dutyApplies = .negated ↔
      a = .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem art15_accessibility_duty_duty_undetermined_iff (a b c : FactStatus) :
    (art15AccessibilityDuty.expected a b c).dutyApplies = .undetermined ↔
      a = .undetermined := by
  cases a <;> cases b <;> cases c <;> decide

theorem art15_accessibility_duty_violation_iff (a b c : FactStatus) :
    (art15AccessibilityDuty.expected a b c).violated = .established ↔
      (a = .established ∧ ((b = .negated ∨ c = .negated))) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art15_accessibility_duty_violation_negated_iff (a b c : FactStatus) :
    (art15AccessibilityDuty.expected a b c).violated = .negated ↔
      (a = .negated ∨ ((b = .established ∧ c = .established))) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art15_accessibility_duty_violation_undetermined_iff (a b c : FactStatus) :
    (art15AccessibilityDuty.expected a b c).violated = .undetermined ↔
      (¬(a = .established ∧ ((b = .negated ∨ c = .negated))) ∧ ¬(a = .negated ∨ ((b = .established ∧ c = .established)))) := by
  cases a <;> cases b <;> cases c <;> decide

/-- 第16条：数据技术与产业创新的国家支持。 -/
@[legal_model] structure Art16TechnologyInnovationSupportOutcome where
  /-- withinStateSupportScope -/
  withinStateSupportScope : FactStatus

@[legal_model] def art16TechnologyInnovationSupport :
    LegalModel (FactStatus → FactStatus → FactStatus → Art16TechnologyInnovationSupportOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 16 "1" "国家支持数据开发利用和数据安全技术研究，鼓励数据开发利用和数据安全等领域的技术推广和商业创新，培育、发展数据开发利用和数据安全产品、产业体系。"
     methods := [.literal]
     conclusion := "国家支持数据开发利用和数据安全技术研究，鼓励技术推广和商业创新，培育、发展产品、产业体系；属于三项之一即落入国家支持范围。"
     scopeNote := "本条为国家支持与鼓励条款，不设罚则。"
     externalFacts := ["是否属于技术研究；是否属于技术推广和商业创新；是否属于培育发展产品、产业体系。"] }, 
   fun researchOnUseAndSecurityTechnology technologyPromotionAndBusinessInnovation dataSecurityProductsAndIndustry => { withinStateSupportScope := ((researchOnUseAndSecurityTechnology).or (technologyPromotionAndBusinessInnovation)).or (dataSecurityProductsAndIndustry) }⟩

theorem art16_technology_innovation_support_support_scope_iff (a b c : FactStatus) :
    (art16TechnologyInnovationSupport.expected a b c).withinStateSupportScope = .established ↔
      (a = .established ∨ b = .established ∨ c = .established) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art16_technology_innovation_support_support_scope_negated_iff (a b c : FactStatus) :
    (art16TechnologyInnovationSupport.expected a b c).withinStateSupportScope = .negated ↔
      (a = .negated ∧ b = .negated ∧ c = .negated) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art16_technology_innovation_support_support_scope_undetermined_iff (a b c : FactStatus) :
    (art16TechnologyInnovationSupport.expected a b c).withinStateSupportScope = .undetermined ↔
      (¬(a = .established ∨ b = .established ∨ c = .established) ∧ ¬(a = .negated ∧ b = .negated ∧ c = .negated)) := by
  cases a <;> cases b <;> cases c <;> decide

/-- 第17条第1款第1句：数据开发利用技术与数据安全标准体系建设。 -/
@[legal_model] structure Art17StandardsSystemPromotionOutcome where
  /-- withinStandardsSystemBuilding -/
  withinStandardsSystemBuilding : FactStatus

@[legal_model] def art17StandardsSystemPromotion :
    LegalModel (FactStatus → FactStatus → Art17StandardsSystemPromotionOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 17 "1" "国家推进数据开发利用技术和数据安全标准体系建设。国务院标准化行政主管部门和国务院有关部门根据各自的职责，组织制定并适时修订有关数据开发利用技术、产品和数据安全相关标准。国家支持企业、社会团体和教育、科研机构等参与标准制定。"
     methods := [.literal]
     conclusion := "国家推进数据开发利用技术和数据安全标准体系建设；属于两个标准体系建设之一即落入本条范围。"
     scopeNote := "本条为政策推进条款；不设罚则。"
     externalFacts := ["是否属于数据开发利用技术标准体系建设；是否属于数据安全标准体系建设。"] }, 
   fun useTechnologyStandardSystem dataSecurityStandardSystem => { withinStandardsSystemBuilding := (useTechnologyStandardSystem).or (dataSecurityStandardSystem) }⟩

theorem art17_standards_system_promotion_standards_system_iff (a b : FactStatus) :
    (art17StandardsSystemPromotion.expected a b).withinStandardsSystemBuilding = .established ↔
      (a = .established ∨ b = .established) := by
  cases a <;> cases b <;> decide

theorem art17_standards_system_promotion_standards_system_negated_iff (a b : FactStatus) :
    (art17StandardsSystemPromotion.expected a b).withinStandardsSystemBuilding = .negated ↔
      (a = .negated ∧ b = .negated) := by
  cases a <;> cases b <;> decide

theorem art17_standards_system_promotion_standards_system_undetermined_iff (a b : FactStatus) :
    (art17StandardsSystemPromotion.expected a b).withinStandardsSystemBuilding = .undetermined ↔
      (¬(a = .established ∨ b = .established) ∧ ¬(a = .negated ∧ b = .negated)) := by
  cases a <;> cases b <;> decide

/-- 第17条第1款第2句：标准化主管部门与有关部门的标准制定修订职责（与第1句同属第17条第1款）。 -/
@[legal_model] structure Art17StandardsFormulationDutyOutcome where
  /-- dutyApplies -/
  dutyApplies : FactStatus
  /-- violated -/
  violated : FactStatus

@[legal_model] def art17StandardsFormulationDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Art17StandardsFormulationDutyOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 17 "1" "国务院标准化行政主管部门和国务院有关部门根据各自的职责，组织制定并适时修订有关数据开发利用技术、产品和数据安全相关标准。"
     methods := [.literal]
     conclusion := "国务院标准化行政主管部门和国务院有关部门根据各自的职责，组织制定并适时修订有关数据开发利用技术、产品和数据安全相关标准；主体与职责范围同时成立时义务成立，未组织制定或未适时修订时违反成立。"
     scopeNote := "本条为部门职责条款，不设直接罚则。"
     externalFacts := ["是否国务院标准化行政主管部门或国务院有关部门；是否在其职责范围内；是否组织制定相关标准；是否适时修订相关标准。"] }, 
   fun isStandardsAuthorityOrDepartment withinOwnDuties organizesFormulation timelyRevises => { dutyApplies := (isStandardsAuthorityOrDepartment).and (withinOwnDuties), violated := ((isStandardsAuthorityOrDepartment).and (withinOwnDuties)).and (((organizesFormulation).and (timelyRevises)).not) }⟩

theorem art17_standards_formulation_duty_duty_iff (a b c d : FactStatus) :
    (art17StandardsFormulationDuty.expected a b c d).dutyApplies = .established ↔
      (a = .established ∧ b = .established) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art17_standards_formulation_duty_duty_negated_iff (a b c d : FactStatus) :
    (art17StandardsFormulationDuty.expected a b c d).dutyApplies = .negated ↔
      (a = .negated ∨ b = .negated) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art17_standards_formulation_duty_duty_undetermined_iff (a b c d : FactStatus) :
    (art17StandardsFormulationDuty.expected a b c d).dutyApplies = .undetermined ↔
      (¬(a = .established ∧ b = .established) ∧ ¬(a = .negated ∨ b = .negated)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art17_standards_formulation_duty_violation_iff (a b c d : FactStatus) :
    (art17StandardsFormulationDuty.expected a b c d).violated = .established ↔
      (a = .established ∧ b = .established ∧ ((c = .negated ∨ d = .negated))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art17_standards_formulation_duty_violation_negated_iff (a b c d : FactStatus) :
    (art17StandardsFormulationDuty.expected a b c d).violated = .negated ↔
      (a = .negated ∨ b = .negated ∨ ((c = .established ∧ d = .established))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art17_standards_formulation_duty_violation_undetermined_iff (a b c d : FactStatus) :
    (art17StandardsFormulationDuty.expected a b c d).violated = .undetermined ↔
      (¬(a = .established ∧ b = .established ∧ ((c = .negated ∨ d = .negated))) ∧ ¬(a = .negated ∨ b = .negated ∨ ((c = .established ∧ d = .established)))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- 第17条第1款第3句：支持企业、社会团体、教育科研机构参与标准制定（与第1、2句同属第17条第1款）。 -/
@[legal_model] structure Art17StandardsParticipationSupportOutcome where
  /-- participationSupported -/
  participationSupported : FactStatus

@[legal_model] def art17StandardsParticipationSupport :
    LegalModel (FactStatus → FactStatus → FactStatus → Art17StandardsParticipationSupportOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 17 "1" "国家支持企业、社会团体和教育、科研机构等参与标准制定。"
     methods := [.literal]
     conclusion := "国家支持企业、社会团体和教育、科研机构等参与标准制定；属于三类主体之一参与标准制定的即受本条支持。"
     scopeNote := "本条为支持参与条款，不设罚则。"
     externalFacts := ["是否有企业参与标准制定；是否有社会团体参与；是否有教育、科研机构等参与。"] }, 
   fun enterpriseParticipation socialGroupParticipation educationAndResearchParticipation => { participationSupported := ((enterpriseParticipation).or (socialGroupParticipation)).or (educationAndResearchParticipation) }⟩

theorem art17_standards_participation_support_participation_support_iff (a b c : FactStatus) :
    (art17StandardsParticipationSupport.expected a b c).participationSupported = .established ↔
      (a = .established ∨ b = .established ∨ c = .established) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art17_standards_participation_support_participation_support_negated_iff (a b c : FactStatus) :
    (art17StandardsParticipationSupport.expected a b c).participationSupported = .negated ↔
      (a = .negated ∧ b = .negated ∧ c = .negated) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art17_standards_participation_support_participation_support_undetermined_iff (a b c : FactStatus) :
    (art17StandardsParticipationSupport.expected a b c).participationSupported = .undetermined ↔
      (¬(a = .established ∨ b = .established ∨ c = .established) ∧ ¬(a = .negated ∧ b = .negated ∧ c = .negated)) := by
  cases a <;> cases b <;> cases c <;> decide

/-- 第18条第1款：检测评估认证服务与专业机构的促进支持。 -/
@[legal_model] structure Art18AssessmentServicePromotionOutcome where
  /-- withinStateSupportScope -/
  withinStateSupportScope : FactStatus

@[legal_model] def art18AssessmentServicePromotion :
    LegalModel (FactStatus → FactStatus → Art18AssessmentServicePromotionOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 18 "1" "国家促进数据安全检测评估、认证等服务的发展，支持数据安全检测评估、认证等专业机构依法开展服务活动。"
     methods := [.literal]
     conclusion := "国家促进数据安全检测评估、认证等服务的发展，支持专业机构依法开展服务活动；属于两类促进之一即落入本条范围。"
     scopeNote := "本条为服务促进条款，不设罚则。"
     externalFacts := ["是否属于促进检测评估、认证等服务发展；是否属于支持专业机构依法开展服务活动。"] }, 
   fun promotesAssessmentServices supportsProfessionalInstitutions => { withinStateSupportScope := (promotesAssessmentServices).or (supportsProfessionalInstitutions) }⟩

theorem art18_assessment_service_promotion_support_scope_iff (a b : FactStatus) :
    (art18AssessmentServicePromotion.expected a b).withinStateSupportScope = .established ↔
      (a = .established ∨ b = .established) := by
  cases a <;> cases b <;> decide

theorem art18_assessment_service_promotion_support_scope_negated_iff (a b : FactStatus) :
    (art18AssessmentServicePromotion.expected a b).withinStateSupportScope = .negated ↔
      (a = .negated ∧ b = .negated) := by
  cases a <;> cases b <;> decide

theorem art18_assessment_service_promotion_support_scope_undetermined_iff (a b : FactStatus) :
    (art18AssessmentServicePromotion.expected a b).withinStateSupportScope = .undetermined ↔
      (¬(a = .established ∨ b = .established) ∧ ¬(a = .negated ∧ b = .negated)) := by
  cases a <;> cases b <;> decide

/-- 第18条第2款：多主体数据安全风险协作。 -/
@[legal_model] structure Art18RiskCollaborationSupportOutcome where
  /-- collaborationSupported -/
  collaborationSupported : FactStatus

@[legal_model] def art18RiskCollaborationSupport :
    LegalModel (FactStatus → FactStatus → Art18RiskCollaborationSupportOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 18 "2" "国家支持有关部门、行业组织、企业、教育和科研机构、有关专业机构等在数据安全风险评估、防范、处置等方面开展协作。"
     methods := [.literal]
     conclusion := "国家支持有关部门、行业组织、企业、教育和科研机构、有关专业机构等在数据安全风险评估、防范、处置等方面开展协作；多方参与与风险协作同时成立时受本条支持。"
     scopeNote := "本条为支持协作条款，不设罚则；参与主体为开放性示例。"
     externalFacts := ["是否有多方主体参与；是否在数据安全风险评估、防范、处置等方面开展协作。"] }, 
   fun multiStakeholderInvolvement collaborationOnAssessmentPreventionDisposal => { collaborationSupported := (multiStakeholderInvolvement).and (collaborationOnAssessmentPreventionDisposal) }⟩

theorem art18_risk_collaboration_support_collaboration_support_iff (a b : FactStatus) :
    (art18RiskCollaborationSupport.expected a b).collaborationSupported = .established ↔
      (a = .established ∧ b = .established) := by
  cases a <;> cases b <;> decide

theorem art18_risk_collaboration_support_collaboration_support_negated_iff (a b : FactStatus) :
    (art18RiskCollaborationSupport.expected a b).collaborationSupported = .negated ↔
      (a = .negated ∨ b = .negated) := by
  cases a <;> cases b <;> decide

theorem art18_risk_collaboration_support_collaboration_support_undetermined_iff (a b : FactStatus) :
    (art18RiskCollaborationSupport.expected a b).collaborationSupported = .undetermined ↔
      (¬(a = .established ∧ b = .established) ∧ ¬(a = .negated ∨ b = .negated)) := by
  cases a <;> cases b <;> decide

/-- 第19条：数据交易管理制度与市场培育。 -/
@[legal_model] structure Art19DataTradingGovernanceOutcome where
  /-- withinStateDataTradingGovernance -/
  withinStateDataTradingGovernance : FactStatus

@[legal_model] def art19DataTradingGovernance :
    LegalModel (FactStatus → FactStatus → FactStatus → Art19DataTradingGovernanceOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 19 "1" "国家建立健全数据交易管理制度，规范数据交易行为，培育数据交易市场。"
     methods := [.literal]
     conclusion := "国家建立健全数据交易管理制度，规范数据交易行为，培育数据交易市场；属于三项之一即落入本条数据交易治理范围。"
     scopeNote := "本条为制度政策条款，不设罚则；数据交易的具体规则由有关法律、行政法规规定。"
     externalFacts := ["是否属于建立健全数据交易管理制度；是否属于规范数据交易行为；是否属于培育数据交易市场。"] }, 
   fun tradingManagementSystem tradingConductRegulation dataTradingMarketCultivation => { withinStateDataTradingGovernance := ((tradingManagementSystem).or (tradingConductRegulation)).or (dataTradingMarketCultivation) }⟩

theorem art19_data_trading_governance_trading_governance_iff (a b c : FactStatus) :
    (art19DataTradingGovernance.expected a b c).withinStateDataTradingGovernance = .established ↔
      (a = .established ∨ b = .established ∨ c = .established) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art19_data_trading_governance_trading_governance_negated_iff (a b c : FactStatus) :
    (art19DataTradingGovernance.expected a b c).withinStateDataTradingGovernance = .negated ↔
      (a = .negated ∧ b = .negated ∧ c = .negated) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art19_data_trading_governance_trading_governance_undetermined_iff (a b c : FactStatus) :
    (art19DataTradingGovernance.expected a b c).withinStateDataTradingGovernance = .undetermined ↔
      (¬(a = .established ∨ b = .established ∨ c = .established) ∧ ¬(a = .negated ∧ b = .negated ∧ c = .negated)) := by
  cases a <;> cases b <;> cases c <;> decide

/-- 第20条：数据安全领域教育与人才培养。 -/
@[legal_model] structure Art20EducationAndTalentSupportOutcome where
  /-- withinStateSupportScope -/
  withinStateSupportScope : FactStatus

@[legal_model] def art20EducationAndTalentSupport :
    LegalModel (FactStatus → FactStatus → FactStatus → Art20EducationAndTalentSupportOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 20 "1" "国家支持教育、科研机构和企业等开展数据开发利用技术和数据安全相关教育和培训，采取多种方式培养数据开发利用技术和数据安全专业人才，促进人才交流。"
     methods := [.literal]
     conclusion := "国家支持教育、科研机构和企业等开展数据开发利用技术和数据安全相关教育和培训，培养专业人才，促进人才交流；属于三项之一即落入国家支持范围。"
     scopeNote := "本条为国家支持条款，不设罚则。"
     externalFacts := ["是否开展相关教育和培训；是否培养专业人才；是否促进人才交流。"] }, 
   fun educationAndTraining talentCultivation talentExchange => { withinStateSupportScope := ((educationAndTraining).or (talentCultivation)).or (talentExchange) }⟩

theorem art20_education_and_talent_support_support_scope_iff (a b c : FactStatus) :
    (art20EducationAndTalentSupport.expected a b c).withinStateSupportScope = .established ↔
      (a = .established ∨ b = .established ∨ c = .established) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art20_education_and_talent_support_support_scope_negated_iff (a b c : FactStatus) :
    (art20EducationAndTalentSupport.expected a b c).withinStateSupportScope = .negated ↔
      (a = .negated ∧ b = .negated ∧ c = .negated) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art20_education_and_talent_support_support_scope_undetermined_iff (a b c : FactStatus) :
    (art20EducationAndTalentSupport.expected a b c).withinStateSupportScope = .undetermined ↔
      (¬(a = .established ∨ b = .established ∨ c = .established) ∧ ¬(a = .negated ∧ b = .negated ∧ c = .negated)) := by
  cases a <;> cases b <;> cases c <;> decide

end CnLaw.Semantics.Economic.DataSecurity.DevelopmentAndSecurity
