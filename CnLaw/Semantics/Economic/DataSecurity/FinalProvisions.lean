import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国数据安全法》第七章 附则（第 53–55 条）

本章规定涉外与特别领域的法律衔接以及施行日期：

- 第53条：涉及国家秘密的数据处理活动适用保密法等；统计、档案工作及涉及个人信息的数据处理活动还应遵守有关法律、行政法规；
- 第54条：军事数据安全保护的办法由中央军事委员会依据本法另行制定；
- 第55条：本法自 2021 年 9 月 1 日起施行。
-/

namespace CnLaw.Semantics.Economic.DataSecurity.FinalProvisions
open CnLaw CnLaw.Organization

/-- 第53条第1款：涉及国家秘密的数据处理活动适用保守国家秘密法等。 -/
@[legal_model] structure Art53StateSecretsLawAppliesOutcome where
  /-- 保密法等法律、行政法规是否适用于该数据处理活动 -/
  stateSecretsLawApplies : FactStatus

@[legal_model] def art53StateSecretsLawApplies :
    LegalModel (FactStatus → FactStatus → Art53StateSecretsLawAppliesOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 53 "1" "开展涉及国家秘密的数据处理活动，适用《中华人民共和国保守国家秘密法》等法律、行政法规的规定。"
     methods := [.literal]
     conclusion := "开展涉及国家秘密的数据处理活动的，适用《中华人民共和国保守国家秘密法》等法律、行政法规的规定；数据处理活动且涉及国家秘密两项同时成立时，保密法等法律、行政法规适用。"
     scopeNote := "本条为法律适用衔接条款，不自行设定具体义务或罚则；国家秘密的界定、保密措施与责任依保守国家秘密法等规定确定。"
     externalFacts := ["是否开展数据处理活动；是否涉及国家秘密。"] }, 
   fun involvesStateSecrets carriesOutDataProcessing => { stateSecretsLawApplies := (involvesStateSecrets).and (carriesOutDataProcessing) }⟩

theorem art53_state_secrets_law_applies_secrecy_law_applies_iff (a b : FactStatus) :
    (art53StateSecretsLawApplies.expected a b).stateSecretsLawApplies = .established ↔
      (a = .established ∧ b = .established) := by
  cases a <;> cases b <;> decide

theorem art53_state_secrets_law_applies_secrecy_law_applies_negated_iff (a b : FactStatus) :
    (art53StateSecretsLawApplies.expected a b).stateSecretsLawApplies = .negated ↔
      (a = .negated ∨ b = .negated) := by
  cases a <;> cases b <;> decide

theorem art53_state_secrets_law_applies_secrecy_law_applies_undetermined_iff (a b : FactStatus) :
    (art53StateSecretsLawApplies.expected a b).stateSecretsLawApplies = .undetermined ↔
      (¬(a = .established ∧ b = .established) ∧ ¬(a = .negated ∨ b = .negated)) := by
  cases a <;> cases b <;> decide

/-- 第53条第2款：统计、档案与个人信息数据处理的其他法律、行政法规叠加适用。 -/
@[legal_model] structure Art53OtherLawsAlsoApplyOutcome where
  /-- 是否叠加适用有关法律、行政法规 -/
  otherLawsAlsoApply : FactStatus

@[legal_model] def art53OtherLawsAlsoApply :
    LegalModel (FactStatus → FactStatus → Art53OtherLawsAlsoApplyOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 53 "2" "在统计、档案工作中开展数据处理活动，开展涉及个人信息的数据处理活动，还应当遵守有关法律、行政法规的规定。"
     methods := [.literal]
     conclusion := "在统计、档案工作中开展数据处理活动，或者开展涉及个人信息的数据处理活动的，除本法外还应当遵守有关法律、行政法规的规定；两类情形任一成立即触发其他法律、行政法规的叠加适用。"
     scopeNote := "本条为叠加适用条款，不列举被叠加的具体法律、行政法规；统计法、档案法、个人信息保护法等是否适用及其具体要求依各该规定确定。本法不因叠加适用而被排除。"
     externalFacts := ["是否在统计、档案工作中开展数据处理活动；是否开展涉及个人信息的数据处理活动。"] }, 
   fun inStatisticsOrArchivesWork involvesPersonalInformation => { otherLawsAlsoApply := (inStatisticsOrArchivesWork).or (involvesPersonalInformation) }⟩

theorem art53_other_laws_also_apply_other_laws_also_apply_iff (a b : FactStatus) :
    (art53OtherLawsAlsoApply.expected a b).otherLawsAlsoApply = .established ↔
      (a = .established ∨ b = .established) := by
  cases a <;> cases b <;> decide

theorem art53_other_laws_also_apply_other_laws_also_apply_negated_iff (a b : FactStatus) :
    (art53OtherLawsAlsoApply.expected a b).otherLawsAlsoApply = .negated ↔
      (a = .negated ∧ b = .negated) := by
  cases a <;> cases b <;> decide

theorem art53_other_laws_also_apply_other_laws_also_apply_undetermined_iff (a b : FactStatus) :
    (art53OtherLawsAlsoApply.expected a b).otherLawsAlsoApply = .undetermined ↔
      (¬(a = .established ∨ b = .established) ∧ ¬(a = .negated ∧ b = .negated)) := by
  cases a <;> cases b <;> decide

/-- 第54条：军事数据安全保护办法由中央军事委员会依据本法另行制定。 -/
@[legal_model] structure Art54MilitaryDataSecurityMeasuresOutcome where
  /-- 军事数据安全保护的特别办法是否适用 -/
  separateMilitaryMeasuresApply : FactStatus

@[legal_model] def art54MilitaryDataSecurityMeasures :
    LegalModel (FactStatus → FactStatus → Art54MilitaryDataSecurityMeasuresOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 54 "1" "军事数据安全保护的办法，由中央军事委员会依据本法另行制定。"
     methods := [.literal]
     conclusion := "军事数据安全保护的办法由中央军事委员会依据本法另行制定；属于军事数据安全保护且由中央军事委员会依据本法另行制定办法时，适用该特别办法。"
     scopeNote := "本条为授权立法条款，不直接设定行为义务或罚则；军事数据安全保护的具体规则以中央军事委员会另行制定的办法为准，其制定应依据本法。"
     externalFacts := ["是否属于军事数据安全保护；是否由中央军事委员会依据本法另行制定办法。"] }, 
   fun militaryDataSecurityProtection measuresFormulatedByCMC => { separateMilitaryMeasuresApply := (militaryDataSecurityProtection).and (measuresFormulatedByCMC) }⟩

theorem art54_military_data_security_measures_separate_measures_iff (a b : FactStatus) :
    (art54MilitaryDataSecurityMeasures.expected a b).separateMilitaryMeasuresApply = .established ↔
      (a = .established ∧ b = .established) := by
  cases a <;> cases b <;> decide

theorem art54_military_data_security_measures_separate_measures_negated_iff (a b : FactStatus) :
    (art54MilitaryDataSecurityMeasures.expected a b).separateMilitaryMeasuresApply = .negated ↔
      (a = .negated ∨ b = .negated) := by
  cases a <;> cases b <;> decide

theorem art54_military_data_security_measures_separate_measures_undetermined_iff (a b : FactStatus) :
    (art54MilitaryDataSecurityMeasures.expected a b).separateMilitaryMeasuresApply = .undetermined ↔
      (¬(a = .established ∧ b = .established) ∧ ¬(a = .negated ∨ b = .negated)) := by
  cases a <;> cases b <;> decide

/-- 第55条：本法自 2021 年 9 月 1 日起施行。 -/
@[legal_model] structure Art55EffectiveDateOutcome where
  /-- 本法在该时点是否已施行 -/
  lawInForce : FactStatus

@[legal_model] def art55EffectiveDate :
    LegalModel (FactStatus → Art55EffectiveDateOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 55 "1" "本法自2021年9月1日起施行。"
     methods := [.literal]
     conclusion := "本法自 2021 年 9 月 1 日起施行；相关行为或事实发生在 2021 年 9 月 1 日及之后的，本法处于施行状态。"
     scopeNote := "仅判定本法的施行时间节点；施行前发生的行为原则上适用行为时的法律，本法的时间效力衔接依《立法法》等规定处理。"
     externalFacts := ["相关行为或事实是否发生在 2021 年 9 月 1 日及之后。"] }, 
   fun onOrAfterEffectiveDate => { lawInForce := onOrAfterEffectiveDate }⟩

theorem art55_effective_date_in_force_iff (a : FactStatus) :
    (art55EffectiveDate.expected a).lawInForce = .established ↔
      a = .established := by
  cases a <;> decide

theorem art55_effective_date_in_force_negated_iff (a : FactStatus) :
    (art55EffectiveDate.expected a).lawInForce = .negated ↔
      a = .negated := by
  cases a <;> decide

theorem art55_effective_date_in_force_undetermined_iff (a : FactStatus) :
    (art55EffectiveDate.expected a).lawInForce = .undetermined ↔
      a = .undetermined := by
  cases a <;> decide

end CnLaw.Semantics.Economic.DataSecurity.FinalProvisions
