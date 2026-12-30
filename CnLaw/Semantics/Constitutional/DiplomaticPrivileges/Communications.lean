import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 使馆公务通讯与无线电收发信机
《中华人民共和国外交特权与豁免条例》第8、9条，1986-09-05 公布施行。
https://www.mfa.gov.cn/wjb_673085/zfxxgk_674865/zcfg/fl/200403/t20040304_9276664.shtml
已确认主体为使馆。一次核一个相对方、一种方法和同一方案涉及的设备手续。
未查明或证据冲突用 undetermined。未满足本路径不推出一般禁止。
-/
namespace CnLaw.Semantics.DiplomaticPrivileges.Communications
open CnLaw CnLaw.Organization

/-- 前三类均指派遣国一方，其他国家的使领馆归入 other。 -/
@[legal_model, legal_non_action] inductive Partner where
  | government | otherEmbassy | consulate | other | unresolved
  deriving DecidableEq, Repr

attribute [legal_auxiliary "已查明不属于第8条所列派遣国机构的相对方，用于检验适用范围"] Partner.other
attribute [legal_auxiliary "相对方归属尚待查明的证据状态"] Partner.unresolved

/-- 第8条的明列通讯方法及开放类别。 -/
@[legal_model, legal_non_action] inductive Medium where
  | courier | bag | plainTelecom | codedTelecom | unlisted | unresolved
  deriving DecidableEq, Repr

attribute [legal_auxiliary "已排除四种明列方法的输入分类，是否适当由独立事实判断"] Medium.unlisted
attribute [legal_auxiliary "能否归入明列方法尚待查明的证据状态"] Medium.unresolved

/-- 逐项核对的手续。同一份同意是否涵盖两项由外部核实。 -/
@[legal_model, legal_non_action] inductive Requirement where
  | installationConsent | useConsent | importCompliance
  deriving DecidableEq, Repr

@[legal_model] def partners : LegalModel (List Partner) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_011", "1986-09-05"⟩ (.ordinary 8) "1"
    "使馆为公务目的可以与派遣国政府以及派遣国其他使馆和领事馆自由通讯。").literalModel
    "公务通讯的相对方限本句所列派遣国机构。" "第8条第1款第1句。" [.government, .otherEmbassy, .consulate]

@[legal_model] def partnersMapping : LegalModel.EnumerationMapping partners :=
  partners.mapSingle "使馆为公务目的可以与派遣国政府以及派遣国其他使馆和领事馆自由通讯"

@[norm_projection] def partnersProjection : LegalModel.EnumerationProjection partners :=
  partnersMapping.statement .permission "使馆"
    (decode := partnersMapping.decodeWrapped "使馆")
    (prerequisites := ["为公务目的"])
    (wrongActors := ["个人"])
    (variants := [(fun _ => "为私人目的可以与派遣国政府自由通讯", none)])

@[legal_model] def media : LegalModel (List Medium) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_011", "1986-09-05"⟩ (.ordinary 8) "1"
    "通讯可以采用一切适当方法，包括外交信使、外交邮袋和明码、密码电信在内。").literalModel
    "列举并不排除其他适当方法。" "第8条第1款第2句。" [.courier, .bag, .plainTelecom, .codedTelecom]

@[legal_model] def mediaMapping : LegalModel.EnumerationMapping media :=
  media.mapSingle "通讯可以采用一切适当方法，包括外交信使、外交邮袋和明码、密码电信在内"

@[norm_projection] def mediaProjection : LegalModel.EnumerationProjection media :=
  mediaMapping.statement .permission "使馆"
    (wrongActors := ["个人"])
    (variants := [(fun _ => "通讯只能采用明码电信", none)])

@[legal_model] def consents : LegalModel (List Requirement) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_011", "1986-09-05"⟩ (.ordinary 9) "1"
    "使馆设置和使用供通讯用的无线电收发信机，必须经中国政府同意。").literalModel
    "设置和使用各须在中国政府同意范围内。" "第9条第1款第1句。" [.installationConsent, .useConsent]

@[legal_model] def consentsMapping : LegalModel.EnumerationMapping consents :=
  consents.mapSingle "使馆设置和使用供通讯用的无线电收发信机，必须经中国政府同意"

@[norm_projection] def consentsProjection : LegalModel.EnumerationProjection consents :=
  consentsMapping.statement .procedure "使馆"
    (decode := consentsMapping.decodeWrapped "使馆")
    (prerequisites := ["设置和使用供通讯用的无线电收发信机"])
    (wrongActors := ["个人"])
    (variants := [(fun _ => "设置和使用供通讯用的无线电收发信机，无须经中国政府同意", none)])

@[legal_model] def imports : LegalModel (List Requirement) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_011", "1986-09-05"⟩ (.ordinary 9) "1"
    "使馆运进上述设备，按中国政府的有关规定办理。").literalModel
    "运进手续独立按中国政府有关规定核实。" "第9条第1款第2句。" [.importCompliance]

@[legal_model] def importsMapping : LegalModel.EnumerationMapping imports :=
  imports.mapSingle "使馆运进上述设备，按中国政府的有关规定办理"

@[norm_projection] def importsProjection : LegalModel.EnumerationProjection imports :=
  importsMapping.statement .procedure "使馆"
    (decode := importsMapping.decodeWrapped "使馆")
    (prerequisites := ["运进无线电收发信机"])
    (wrongActors := ["个人"])
    (variants := [(fun _ => "运进上述设备，按派遣国政府的有关规定办理", none)])

/-- 身份未定仍可能是列举机构。 -/
@[legal_model] def partnerBasis (p : Partner) : FactStatus :=
  if p = .unresolved then .undetermined else FactStatus.ofBool (decide (p ∈ partners.expected))

/-- 即使无法归类，若已独立确认适当，仍可走开放路径。 -/
@[legal_model] def mediumBasis (m : Medium) (appropriate : FactStatus) : FactStatus :=
  if m ∈ media.expected then .established
  else if m = .unresolved then FactStatus.undetermined.or appropriate
  else appropriate

@[legal_model] def communication :
    LegalModel (FactStatus → Partner → Medium → FactStatus → FactStatus) :=
  ⟨{ partners.reading with
       source := .inEdition ⟨"cn_02_011", "1986-09-05"⟩ 8 "1"
         "使馆为公务目的可以与派遣国政府以及派遣国其他使馆和领事馆自由通讯。通讯可以采用一切适当方法，包括外交信使、外交邮袋和明码、密码电信在内。"
       conclusion := "公务、相对方和方法三项合取。"
       scopeNote := "只判断第8条依据，不代替第9条手续。"
       externalFacts := ["公务目的、相对方归属、通讯方法分类及独立适当性判断"] },
   fun official p m suitable => (official.and (partnerBasis p)).and (mediumBasis m suitable)⟩

/-- 每项分别输入是否涉及及手续是否满足。仅明确不涉及时才可直接跳过。 -/
@[legal_model] def radio :
    LegalModel ((Requirement → FactStatus) → (Requirement → FactStatus) → FactStatus) :=
  ⟨{ consents.reading with
       source := .inEdition ⟨"cn_02_011", "1986-09-05"⟩ 9 "1"
         "使馆设置和使用供通讯用的无线电收发信机，必须经中国政府同意。使馆运进上述设备，按中国政府的有关规定办理。"
       conclusion := "方案涉及的每项手续都须满足。"
       scopeNote := "限供通讯用的无线电收发信机，不推定运进即使用。"
       externalFacts := ["是否设置、使用、运进该设备，中国政府同意的覆盖范围及运进合规情况"] },
   fun involved met => FactStatus.all ((consents.expected ++ imports.expected).map
     fun r => (involved r).not.or (met r))⟩

@[legal_model] def planBasis (official : FactStatus) (p : Partner) (m : Medium)
    (suitable : FactStatus) (involved met : Requirement → FactStatus) : FactStatus :=
  (communication.expected official p m suitable).and (radio.expected involved met)

/-- 以第9条为主条，联读第8条。运进合规本身不证明使用已获同意。 -/
@[legal_model] def plan :
    LegalModel (FactStatus → Partner → Medium → FactStatus →
      (Requirement → FactStatus) → (Requirement → FactStatus) → FactStatus) :=
  ⟨{ radio.reading with
       methods := [.literal, .systematic]
       supporting := [⟨communication.reading.source, .relatedProvision, "核对同一方案的公务通讯依据。"⟩]
       conclusion := "公务通讯有第8条依据且所涉设备手续符合第9条，方案才通过两条的合并核对。"
       scopeNote := "限外国驻华使馆的同一通讯方案，第26、27条的个案调整另核。"
       externalFacts := communication.reading.externalFacts ++ radio.reading.externalFacts },
   planBasis⟩

/-- 第8条整条来源与公开通讯模型绑定。 -/
theorem communication_source : communication.reading.source =
    LawSource.SourceText.inEdition ⟨"cn_02_011", "1986-09-05"⟩ (.ordinary 8) "1"
      "使馆为公务目的可以与派遣国政府以及派遣国其他使馆和领事馆自由通讯。通讯可以采用一切适当方法，包括外交信使、外交邮袋和明码、密码电信在内。" := rfl

/-- 第9条整条来源同时绑定设备模型与公开方案主来源。 -/
theorem radio_plan_source : radio.reading.source =
    LawSource.SourceText.inEdition ⟨"cn_02_011", "1986-09-05"⟩ (.ordinary 9) "1"
      "使馆设置和使用供通讯用的无线电收发信机，必须经中国政府同意。使馆运进上述设备，按中国政府的有关规定办理。" ∧
    plan.reading.source = radio.reading.source := ⟨rfl, rfl⟩

theorem communication_iff (o : FactStatus) (p : Partner) (m : Medium) (s : FactStatus) :
    communication.expected o p m s = .established ↔
      (o = .established ∧ (p = .government ∨ p = .otherEmbassy ∨ p = .consulate)) ∧
      (m = .courier ∨ m = .bag ∨ m = .plainTelecom ∨ m = .codedTelecom ∨ s = .established) := by
  change (o.and (partnerBasis p)).and (mediumBasis m s) = .established ↔ _
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff]
  apply and_congr
  · apply and_congr Iff.rfl
    cases p <;> decide
  · cases m <;> cases s <;> decide

theorem communication_pending_iff (o : FactStatus) (p : Partner) (m : Medium) (s : FactStatus) :
    communication.expected o p m s = .undetermined ↔
      ((o.and (partnerBasis p)) = .undetermined ∧ mediumBasis m s ≠ .negated) ∨
      ((o.and (partnerBasis p)) ≠ .negated ∧ mediumBasis m s = .undetermined) :=
  FactStatus.and_eq_undetermined_iff _ _

theorem partner_pending (m : Medium) (s : FactStatus) :
    communication.expected .established .unresolved m s = .undetermined ↔
      mediumBasis m s ≠ .negated := by
  change FactStatus.undetermined.and (mediumBasis m s) = .undetermined ↔ _
  cases mediumBasis m s <;> decide

theorem radio_iff (i h : Requirement → FactStatus) :
    radio.expected i h = .established ↔
      ∀ r, i r = .negated ∨ h r = .established := by
  change FactStatus.all ((consents.expected ++ imports.expected).map
    fun r => (i r).not.or (h r)) = .established ↔ _
  rw [FactStatus.all_eq_established_iff]
  simp only [List.forall_mem_map, FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]
  constructor
  · intro ok r
    exact ok r (by cases r <;> decide)
  · intro ok r _
    exact ok r

theorem radio_failure_iff (i h : Requirement → FactStatus) :
    radio.expected i h = .negated ↔
      ∃ r, i r = .established ∧ h r = .negated := by
  change FactStatus.all ((consents.expected ++ imports.expected).map
    fun r => (i r).not.or (h r)) = .negated ↔ _
  rw [FactStatus.all_eq_negated_iff]
  constructor
  · rintro ⟨x, hx, hn⟩
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨r, (FactStatus.not_eq_negated_iff _).mp
      ((FactStatus.or_eq_negated_iff _ _).mp hn).1, ((FactStatus.or_eq_negated_iff _ _).mp hn).2⟩
  · rintro ⟨r, hi, hh⟩
    exact ⟨_, List.mem_map.mpr ⟨r, by cases r <;> decide, rfl⟩, by simp [hi, hh]; rfl⟩

theorem communication_failure_iff (o : FactStatus) (p : Partner) (m : Medium) (s : FactStatus) :
    communication.expected o p m s = .negated ↔
      (o = .negated ∨ p = .other) ∨ (m = .unlisted ∧ s = .negated) := by
  change (o.and (partnerBasis p)).and (mediumBasis m s) = .negated ↔ _
  rw [FactStatus.and_eq_negated_iff, FactStatus.and_eq_negated_iff]
  apply or_congr
  · apply or_congr Iff.rfl
    cases p <;> decide
  · cases m <;> cases s <;> decide

/-- 缺少手续时，尚不能确认是否涉及该设备环节，也不能断言违反手续要求。 -/
theorem radio_pending_iff (i h : Requirement → FactStatus) :
    radio.expected i h = .undetermined ↔
      (¬ ∃ r, i r = .established ∧ h r = .negated) ∧
      ¬ (∀ r, i r = .negated ∨ h r = .established) := by
  rw [← radio_failure_iff, ← radio_iff]
  cases radio.expected i h <;> decide

theorem plan_iff (o : FactStatus) (p : Partner) (m : Medium) (s : FactStatus)
    (i h : Requirement → FactStatus) :
    planBasis o p m s i h = .established ↔
      communication.expected o p m s = .established ∧
      ∀ r, i r = .negated ∨ h r = .established := by
  rw [planBasis, FactStatus.and_eq_established_iff, radio_iff]

theorem plan_failure_iff (o : FactStatus) (p : Partner) (m : Medium) (s : FactStatus)
    (i h : Requirement → FactStatus) :
    planBasis o p m s i h = .negated ↔
      communication.expected o p m s = .negated ∨
      ∃ r, i r = .established ∧ h r = .negated := by
  rw [planBasis, FactStatus.and_eq_negated_iff, radio_failure_iff]

theorem plan_pending_iff (o : FactStatus) (p : Partner) (m : Medium) (s : FactStatus)
    (i h : Requirement → FactStatus) :
    planBasis o p m s i h = .undetermined ↔
      (communication.expected o p m s = .undetermined ∧ radio.expected i h ≠ .negated) ∨
      (communication.expected o p m s ≠ .negated ∧ radio.expected i h = .undetermined) :=
  FactStatus.and_eq_undetermined_iff _ _

/-- 公开方案的肯定结果直接由公务、相对方、方法和各项手续刻画。 -/
theorem public_plan_iff (o : FactStatus) (p : Partner) (m : Medium) (s : FactStatus)
    (i h : Requirement → FactStatus) :
    plan.expected o p m s i h = .established ↔
      ((o = .established ∧ (p = .government ∨ p = .otherEmbassy ∨ p = .consulate)) ∧
       (m = .courier ∨ m = .bag ∨ m = .plainTelecom ∨ m = .codedTelecom ∨ s = .established)) ∧
      ∀ r, i r = .negated ∨ h r = .established := by
  change planBasis o p m s i h = .established ↔ _
  rw [plan_iff, communication_iff]

/-- 一项明确不满足即否定；其余未知事实不掩盖该结果。 -/
theorem public_plan_failure_iff (o : FactStatus) (p : Partner) (m : Medium) (s : FactStatus)
    (i h : Requirement → FactStatus) :
    plan.expected o p m s i h = .negated ↔
      ((o = .negated ∨ p = .other) ∨ (m = .unlisted ∧ s = .negated)) ∨
      ∃ r, i r = .established ∧ h r = .negated := by
  change planBasis o p m s i h = .negated ↔ _
  rw [plan_failure_iff, communication_failure_iff]

-- 仅使用既有设备，其他手续的事实不改变使用同意的三态。
theorem existing_radio_use (h : Requirement → FactStatus) :
    planBasis .established .consulate .codedTelecom .undetermined
      (fun r => if r = .useConsent then .established else .negated) h = h .useConsent := by
  change (FactStatus.established.and
    (FactStatus.established.and ((FactStatus.negated.or (h .useConsent)).and
      (FactStatus.established.and .established)))) = _
  cases h .useConsent <;> rfl

-- 同为公务密码电信，手续齐全时通过，单缺使用同意或单缺运进手续时均不通过。
example : planBasis .established .government .codedTelecom .undetermined
    (fun _ => .established) (fun _ => .established) = .established := rfl

example : planBasis .established .government .codedTelecom .undetermined
    (fun _ => .established)
    (fun r => if r = .useConsent then .negated else .established) = .negated := rfl

example : planBasis .established .government .codedTelecom .undetermined
    (fun _ => .established)
    (fun r => if r = .importCompliance then .negated else .established) = .negated := rfl

-- 运进合规且设置已获同意，使用同意尚待核实。
example : plan.expected .established .government .codedTelecom .undetermined
    (fun _ => .established)
    (fun r => if r = .useConsent then .undetermined else .established) = .undetermined := rfl

-- 尚不清楚是否设置设备且没有设置同意，保留未定。
example : planBasis .established .government .codedTelecom .undetermined
    (fun r => if r = .installationConsent then .undetermined else .established)
    (fun r => if r = .installationConsent then .negated else .established) = .undetermined := rfl

-- 不涉及该设备的方案可走开放方法路径，但相对方仍须合格。
example : planBasis .established .otherEmbassy .unlisted .established
    (fun _ => .negated) (fun _ => .undetermined) = .established := rfl

example : planBasis .established .other .unlisted .established
    (fun _ => .negated) (fun _ => .undetermined) = .negated := rfl

example : communication.expected .established .government .unresolved .negated =
    .undetermined := rfl

-- 政府同意不补足公务目的。仅运进时，只看运进手续。
example : planBasis .negated .government .codedTelecom .undetermined
    (fun _ => .established) (fun _ => .established) = .negated := rfl

example : radio.expected
    (fun r => if r = .importCompliance then .established else .negated)
    (fun r => if r = .importCompliance then .established else .negated) = .established := rfl

end CnLaw.Semantics.DiplomaticPrivileges.Communications
