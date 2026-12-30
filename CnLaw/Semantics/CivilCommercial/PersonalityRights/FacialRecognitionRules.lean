import CnLaw.Generated.EditionHistory
import CnLaw.Generated.ValidityEvents
import CnLaw.Kernel.Edition
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 人脸识别司法解释 · 人格权益侵害、同意抗辩、免责联动、物业刷脸与不溯及既往边界

法源：《最高人民法院关于审理使用人脸识别技术处理个人信息相关民事案件适用法律若干问题的规定》
（法释〔2021〕15号，2021-06-08 审判委员会通过，2021-07-27 公布，最高法官网 2021-07-28 发布，2021-08-01 施行，语料 `corpus/facial_recognition_rules.md`）。
官方发布页：https://www.court.gov.cn/fabu/xiangqing/315851.html

已建模核心条款与结构导航：
- **版本与施行（第 16 条第 1、2 款）**：登记本规定版本家族与整法施行效力（`commencement`），并建模行为发生于 2021-08-01 之前不适用本规定的时间边界（`applicableByConductDate`）。
- **侵害自然人人格权益八类情形（第 2 条）**：逐项建模第 2 条第（一）至（八）项侵害情形（`infringementEstablished`），任一项成立即认定侵害成立。
- **无效同意抗辩与“必需例外”（第 4 条）**：建模捆绑、强迫及以同意为提供产品/服务前提的三类无效抗辩情形，精确区分第（一）项“处理人脸信息属于提供产品或者服务所必需”的除外边界（`consentDefenseRejected`）。
- **五类法定免责事由与第 4 条跨条联动（第 5 条、第 6 条第 3 款）**：建模第 5 条五类免责事由（`civilLiabilityExempt`），严格证成第 4 条无效同意抗辩对第 5 条第（四）项同意免责的阻断效应，以及第（一）（二）（三）（五）项非同意免责事由的独立存续，并单列信息处理者就第 5 条免责承担举证责任的规则（`exemptionBurdenSatisfied`）。
- **财产损害赔偿与合理维权开支（第 8 条）**：以精确整数“分”（1 元 = 100 分）核算财产损失、调查取证合理费用与酌定计入的合理律师费（`recoverablePropertyDamagesFen`），状态未核定时返回 `none` 而不静默归零。
- **人格权侵害禁令、物业唯一刷脸救济、格式条款无效与法定删除权（第 9–12 条）**：分别核验禁令三要件（`injunctionPrerequisitesMet`）、物业服务企业以人脸识别作为唯一验证方式时不同意业主的替代验证请求权（`propertyAlternativeAccessSupported`）、三类无效格式条款（`standardClauseInvalid`）及违约情形下不受“未约定删除”抗辩限制的法定删除权（`deletionClaimSupported`）。

建模边界与诚实留白：
- 第 3 条综合考量因素、第 7 条多主体过错比例与民法典第 1168–1171/1195–1197 条转致适用、第 8 条“合理”律师费数额酌定、第 9 条“难以弥补的损害”及是否作出禁令的司法裁量、第 13 条合并审理、第 14 条公益诉讼、第 15 条死者近亲属依民法典第 994 条请求（参见 `CnLaw.Semantics.DeceasedPersonality`），均不越界替代审理者作个案裁量，涉及事实判断的要件均以 `FactStatus` 显式保留 `.undetermined`。
-/

namespace CnLaw.Semantics.CivilCommercial.PersonalityRights.FacialRecognitionRules

open CnLaw
open CnLaw.Organization
open CnLaw.Generated.EditionHistory
open CnLaw.Generated.ValidityEvents

/-! ## 一、版本家族、整法施行与不溯及既往边界（第 16 条） -/

/-- 已登记的 2021 年发布版本（法释〔2021〕15号，2021-06-08 通过、2021-07-27 公布、最高法官网 2021-07-28 发布、2021-08-01 施行；语料版本登记标识沿用 `edition_facial_recognition_rules_2021_06_08`）。 -/
inductive Edition where
  | v2021
  deriving DecidableEq, Repr

@[legal_edition_family]
def facialRecognitionFamily : CnLaw.Edition.Family Edition :=
  { instrument := edition_facial_recognition_rules_2021_06_08.instrument
    registered := [(.v2021, ⟨edition_facial_recognition_rules_2021_06_08,
      "最高人民法院关于审理使用人脸识别技术处理个人信息相关民事案件适用法律若干问题的规定"⟩)]
    nonempty := by decide
    sameInstrument := by decide
    uniqueKeys := by decide
    uniqueValues := by decide
    pinnedVersions := [(.v2021, ⟨edition_facial_recognition_rules_2021_06_08,
      editionVersion_facial_recognition_rules⟩)] }

/-- 第 16 条第 1 款：整法自 2021 年 8 月 1 日起施行，由固定版本登记提供效力值。 -/
@[legal_model, legal_validity_event]
def commencement : LegalModel CnLaw.TemporalValidity.Directive :=
  LegalModel.validity
    { source := review_facial_recognition_rules_2021_06_08_16_1.source
      methods := [.literal]
      conclusion := "第16条第1款明确规定本规定自2021年8月1日起施行。"
      scopeNote := "仅登记整法文本施行日，个案行为时间边界由第16条第2款单独核验。" }
    review_facial_recognition_rules_2021_06_08_16_1 rfl

/-- 第 16 条第 2 款：行为发生在本规定施行前（2021-08-01 之前）的，不适用本规定。
输入 `conductDate` 为 `YYYYMMDD` 整数日期，`none` 表示行为发生日期尚未核定。 -/
@[legal_model]
def applicableByConductDate : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := facialRecognitionFamily.source .v2021 (.ordinary 16) "2"
       "信息处理者使用人脸识别技术处理人脸信息、处理基于人脸识别技术生成的人脸信息的行为发生在本规定施行前的，不适用本规定。"
     supporting := [⟨review_facial_recognition_rules_2021_06_08_16_1.source, .relatedProvision,
       "第16条第1款确定本规定施行日为2021年8月1日（20210801）。"⟩]
     methods := [.literal, .systematic]
     conclusion := "行为发生日期早于20210801时不适用本规定；20210801及以后适用；日期未核定时保持待定。"
     scopeNote := "仅核验单次行为发生日与2021-08-01施行日的前后关系，不处理跨施行日持续侵权行为的切分裁量。"
     assumptions := ["日期采用八位公历整数 YYYYMMDD 编码，施行日对应 20210801。"]
     externalFacts := ["信息处理者实施人脸信息处理行为的实际发生日期。"] },
   fun conductDate =>
     match conductDate with
     | none => .undetermined
     | some d => FactStatus.ofBool (decide (20210801 ≤ d))⟩

theorem art16p2_applicable_iff (d : Nat) :
    applicableByConductDate.expected (some d) = .established ↔ 20210801 ≤ d := by
  by_cases h : 20210801 ≤ d <;> simp [applicableByConductDate, FactStatus.ofBool, h]

theorem art16p2_inapplicable_before_effective_date (d : Nat) (h : d < 20210801) :
    applicableByConductDate.expected (some d) = .negated := by
  have hnot : ¬ (20210801 ≤ d) := Nat.not_le.mpr h
  simp [applicableByConductDate, FactStatus.ofBool, hnot]

theorem art16p2_effective_boundary :
    applicableByConductDate.expected (some 20210731) = .negated ∧
    applicableByConductDate.expected (some 20210801) = .established ∧
    applicableByConductDate.expected none = .undetermined := by
  decide

/-! ## 二、纯逻辑辅助：Strong Kleene 列表析取 -/

@[legal_auxiliary "Strong Kleene 列表析取纯逻辑辅助函数，用于组合多条并列情形而不折叠待定状态"]
def anyStatus : List FactStatus → FactStatus
  | [] => .negated
  | x :: xs => FactStatus.or x (anyStatus xs)

@[legal_auxiliary "Strong Kleene 列表析取成立充要条件的纯逻辑引理"]
private theorem anyStatus_cons_established_iff (x : FactStatus) (xs : List FactStatus) :
    anyStatus (x :: xs) = .established ↔ x = .established ∨ anyStatus xs = .established := by
  simp only [anyStatus]
  cases x <;> cases anyStatus xs <;> decide

@[legal_auxiliary "Strong Kleene 空列表析取不为成立的纯逻辑引理"]
private theorem anyStatus_nil_established_iff :
    anyStatus [] = .established ↔ False := by
  decide

@[legal_auxiliary "Strong Kleene 列表析取否定充要条件的纯逻辑引理"]
private theorem anyStatus_eq_negated_iff : ∀ (xs : List FactStatus),
    anyStatus xs = .negated ↔ ∀ x ∈ xs, x = .negated
  | [] => by simp [anyStatus]
  | x :: xs => by
    simp only [anyStatus, FactStatus.or_eq_negated_iff, anyStatus_eq_negated_iff xs,
      List.mem_cons, forall_eq_or_imp]

/-! ## 三、第 2 条：八类侵害自然人人格权益情形 -/

/-- 第 2 条第（一）至（八）项侵害自然人人格权益情形的案件事实状态记录。 -/
@[legal_model]
structure InfringementProfile where
  /-- （一）在经营场所、公共场所违反法律、行政法规规定使用人脸识别技术进行验证、辨识或者分析。 -/
  unlawfulVenueRecognition : FactStatus
  /-- （二）未公开处理人脸信息的规则或者未明示处理的目的、方式、范围。 -/
  undisclosedRulesOrPurpose : FactStatus
  /-- （三）基于个人同意处理但未征得单独同意，或者未依法征得书面同意。 -/
  lackingSeparateOrWrittenConsent : FactStatus
  /-- （四）违反明示或者双方约定的处理目的、方式、范围等。 -/
  exceedingDisclosedOrAgreedScope : FactStatus
  /-- （五）未采取应有技术或必要措施确保安全，致使人脸信息泄露、篡改、丢失。 -/
  securityFailureCausingBreach : FactStatus
  /-- （六）违反法律、行政法规规定或者双方约定，向他人提供人脸信息。 -/
  unlawfulThirdPartyDisclosure : FactStatus
  /-- （七）违背公序良俗处理人脸信息。 -/
  contraryToPublicOrderAndMorals : FactStatus
  /-- （八）违反合法、正当、必要原则处理人脸信息的其他情形。 -/
  otherPrincipleViolation : FactStatus
  deriving DecidableEq, Repr

/-- 第 2 条：八类情形中任一项成立，人民法院应当认定属于侵害自然人人格权益的行为。 -/
@[legal_model]
def infringementEstablished : LegalModel (InfringementProfile → FactStatus) :=
  ⟨{ source := facialRecognitionFamily.source .v2021 (.ordinary 2) "1"
       "信息处理者处理人脸信息有下列情形之一的，人民法院应当认定属于侵害自然人人格权益的行为："
     methods := [.literal]
     conclusion := "第2条列举的八类情形系并列析取关系，任一项成立即认定构成侵害自然人人格权益的行为；八项均被否定时不构成本条侵害。"
     scopeNote := "仅判定是否落入第2条侵害行为清单，不替代第3条责任大小考量或第5条免责抗辩核验。"
     externalFacts := ["各项具体违法、违约、未明示、未单独/书面同意或泄露篡改丢失事实的核定结果。"] },
   fun p => anyStatus
     [ p.unlawfulVenueRecognition
     , p.undisclosedRulesOrPurpose
     , p.lackingSeparateOrWrittenConsent
     , p.exceedingDisclosedOrAgreedScope
     , p.securityFailureCausingBreach
     , p.unlawfulThirdPartyDisclosure
     , p.contraryToPublicOrderAndMorals
     , p.otherPrincipleViolation ]⟩

theorem art2_infringement_iff (p : InfringementProfile) :
    infringementEstablished.expected p = .established ↔
      p.unlawfulVenueRecognition = .established ∨
      p.undisclosedRulesOrPurpose = .established ∨
      p.lackingSeparateOrWrittenConsent = .established ∨
      p.exceedingDisclosedOrAgreedScope = .established ∨
      p.securityFailureCausingBreach = .established ∨
      p.unlawfulThirdPartyDisclosure = .established ∨
      p.contraryToPublicOrderAndMorals = .established ∨
      p.otherPrincipleViolation = .established := by
  simp [infringementEstablished, anyStatus_cons_established_iff, anyStatus_nil_established_iff]

theorem art2_all_negated_no_infringement :
    infringementEstablished.expected
      ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩ =
      .negated := by
  decide

/-! ## 四、第 4 条：三类无效同意抗辩与“必需例外” -/

/-- 第 4 条：信息处理者以已征得自然人或其监护人同意为由抗辩时的审查输入。 -/
@[legal_model]
structure ConsentDefenseInput where
  /-- 信息处理者主张已征得自然人或者其监护人同意。 -/
  consentClaimed : FactStatus
  /-- （一）要求自然人同意处理其人脸信息才提供产品或者服务。 -/
  conditionedOnProductOrService : FactStatus
  /-- （一）但书：处理人脸信息属于提供产品或者服务所必需。 -/
  necessaryForProductOrService : FactStatus
  /-- （二）以与其他授权捆绑等方式要求自然人同意处理其人脸信息。 -/
  bundledWithOtherAuth : FactStatus
  /-- （三）强迫或者变相强迫自然人同意处理其人脸信息的其他情形。 -/
  otherCoercion : FactStatus
  deriving DecidableEq, Repr

/-- 第 4 条三类无效同意瑕疵条件（不乘以是否主张抗辩 `consentClaimed`），供第 4 条同意抗辩审查与第 5 条第（四）项免责联动共同复用。 -/
@[legal_auxiliary "第 4 条三类无效同意瑕疵条件的共享逻辑谓词，由同文件已绑定法源的 consentDefenseRejected 与 civilLiabilityExempt 共同复用，避免第 5 条第（四）项联动受 consentClaimed 双重否定绕过"]
def consentVitiated (c : ConsentDefenseInput) : FactStatus :=
  let item1 := c.conditionedOnProductOrService.and c.necessaryForProductOrService.not
  anyStatus [item1, c.bundledWithOtherAuth, c.otherCoercion]

/-- 第 4 条：存在三类情形之一时，信息处理者以已征得同意为由抗辩的，人民法院不予支持。
第（一）项仅在要求同意才提供产品/服务且处理人脸信息不属于提供该产品/服务所必需时触发。 -/
@[legal_model]
def consentDefenseRejected : LegalModel (ConsentDefenseInput → FactStatus) :=
  ⟨{ source := facialRecognitionFamily.source .v2021 (.ordinary 4) "1"
       "有下列情形之一，信息处理者以已征得自然人或者其监护人同意为由抗辩的，人民法院不予支持："
     methods := [.literal, .systematic]
     conclusion := "同意抗辩在满足“非必需的拒绝服务强制”“与其他授权捆绑”或“其他强迫/变相强迫”任一情形时不予支持；属于提供产品或服务所必需时，不触发第（一）项，但仍受第（二）（三）项约束。"
     scopeNote := "仅判定同意抗辩是否被第4条排除，不自动认定不存在第5条其他非同意免责事由。"
     externalFacts := ["是否主张同意抗辩、是否以同意为提供服务前提、处理人脸信息是否为服务所必需、是否存在捆绑或其他强迫。"] },
   fun c => c.consentClaimed.and (consentVitiated c)⟩

theorem art4_consent_defense_rejected_iff (c : ConsentDefenseInput) :
    consentDefenseRejected.expected c = .established ↔
      c.consentClaimed = .established ∧
      ((c.conditionedOnProductOrService = .established ∧
        c.necessaryForProductOrService = .negated) ∨
       c.bundledWithOtherAuth = .established ∨
       c.otherCoercion = .established) := by
  have hnot (s : FactStatus) : s.not = .established ↔ s = .negated := by
    cases s <;> decide
  simp [consentDefenseRejected, consentVitiated, FactStatus.and_eq_established_iff,
    anyStatus_cons_established_iff, anyStatus_nil_established_iff, hnot]

/-- 第 4 条第（一）项但书：当处理人脸信息确为提供产品/服务所必需，且无捆绑或其他强迫时，第 4 条不排除同意抗辩。 -/
theorem art4_necessary_service_shields_item1 (claimed cond : FactStatus) :
    consentDefenseRejected.expected ⟨claimed, cond, .established, .negated, .negated⟩ = .negated := by
  cases claimed <;> cases cond <;> decide

/-- 第 4 条第（二）（三）项独立性：即使处理人脸信息属于服务所必需，捆绑授权或强迫仍使同意抗辩不被支持。 -/
theorem art4_bundled_rejects_even_if_necessary (cond other : FactStatus) :
    consentDefenseRejected.expected ⟨.established, cond, .established, .established, other⟩ =
      .established := by
  cases cond <;> cases other <;> decide

/-! ## 五、第 5 条、第 6 条第 3 款：五类免责事由、第 4 条跨条联动与举证责任 -/

/-- 第 5 条第（一）至（五）项法定免责事由输入。 -/
@[legal_model]
structure ExemptionInput where
  /-- （一）为应对突发公共卫生事件，或者紧急情况下为保护自然人的生命健康和财产安全所必需。 -/
  publicHealthOrEmergency : FactStatus
  /-- （二）为维护公共安全，依据国家有关规定在公共场所使用人脸识别技术。 -/
  publicSecurityStatute : FactStatus
  /-- （三）为公共利益实施新闻报道、舆论监督等行为在合理的范围内处理人脸信息。 -/
  publicInterestNewsSupervision : FactStatus
  /-- （四）在自然人或者其监护人同意的范围内合理处理人脸信息。 -/
  withinConsentScope : FactStatus
  /-- （五）符合法律、行政法规规定的其他情形。 -/
  otherStatutoryGround : FactStatus
  deriving DecidableEq, Repr

/-- 第 5 条与第 4 条跨条联动：五类免责事由任一成立即支持不承担民事责任的主张；
其中第（四）项“在同意范围内合理处理”受第 4 条约束，若同意抗辩被第 4 条排除则第（四）项不成立。 -/
@[legal_model]
def civilLiabilityExempt : LegalModel (ExemptionInput → ConsentDefenseInput → FactStatus) :=
  ⟨{ source := facialRecognitionFamily.source .v2021 (.ordinary 5) "1"
       "有下列情形之一，信息处理者主张其不承担民事责任的，人民法院依法予以支持："
     supporting := [⟨facialRecognitionFamily.source .v2021 (.ordinary 4) "1"
       "有下列情形之一，信息处理者以已征得自然人或者其监护人同意为由抗辩的，人民法院不予支持：",
       .relatedProvision, "第4条排除无效同意抗辩，从而阻断基于该无效同意主张第5条第（四）项免责。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第5条五类免责事由为析取关系；第（四）项同意免责须同时满足同意抗辩未被第4条排除，其余四项非同意免责事由不受第4条无效同意阻断。"
     scopeNote := "仅判定实体免责要件在联核下的成立状态；举证责任分配另由第6条第3款核验。"
     externalFacts := ["第5条五类法定免责事实及第4条同意抗辩瑕疵事实的核定结果。"] },
   fun ex cd =>
     let effectiveConsentExemption :=
       ex.withinConsentScope.and (consentVitiated cd).not
     anyStatus
       [ ex.publicHealthOrEmergency
       , ex.publicSecurityStatute
       , ex.publicInterestNewsSupervision
       , effectiveConsentExemption
       , ex.otherStatutoryGround ]⟩

/-- 第 5 条五类免责事由与第 4 条跨条联动的全称充要刻画：
任一非同意免责事由成立，或第（四）项在同意范围内合理处理成立且不存在第 4 条三类同意瑕疵时，免责成立。 -/
theorem art5_civil_liability_exempt_iff (ex : ExemptionInput) (cd : ConsentDefenseInput) :
    civilLiabilityExempt.expected ex cd = .established ↔
      ex.publicHealthOrEmergency = .established ∨
      ex.publicSecurityStatute = .established ∨
      ex.publicInterestNewsSupervision = .established ∨
      (ex.withinConsentScope = .established ∧
        ((cd.conditionedOnProductOrService = .negated ∨
          cd.necessaryForProductOrService = .established) ∧
         cd.bundledWithOtherAuth = .negated ∧
         cd.otherCoercion = .negated)) ∨
      ex.otherStatutoryGround = .established := by
  have hvit : (consentVitiated cd).not = .established ↔
      ((cd.conditionedOnProductOrService = .negated ∨
        cd.necessaryForProductOrService = .established) ∧
       cd.bundledWithOtherAuth = .negated ∧
       cd.otherCoercion = .negated) := by
    simp only [consentVitiated]
    cases cd.conditionedOnProductOrService <;> cases cd.necessaryForProductOrService <;>
      cases cd.bundledWithOtherAuth <;> cases cd.otherCoercion <;> decide
  simp [civilLiabilityExempt, anyStatus_cons_established_iff, anyStatus_nil_established_iff,
    FactStatus.and_eq_established_iff, hvit]

/-- 跨条联动补强定理：只要存在第 4 条无效同意瑕疵，无论 `consentClaimed` 为肯定、否定或待定，
均直接阻断仅依赖第 5 条第（四）项同意免责的主张。 -/
theorem art4_vitiated_consent_blocks_art5_regardless_of_claimed
    (scope : FactStatus) (cd : ConsentDefenseInput)
    (hv : consentVitiated cd = .established) :
    civilLiabilityExempt.expected ⟨.negated, .negated, .negated, scope, .negated⟩ cd = .negated := by
  have h1 : FactStatus.and scope (consentVitiated cd).not = .negated := by
    rw [hv]
    cases scope <;> decide
  simp [civilLiabilityExempt, h1, anyStatus, FactStatus.or]

/-- 跨条联动核心定理：仅依赖第 5 条第（四）项同意免责时，若同意落入第 4 条无效抗辩情形，免责主张被阻断。 -/
theorem art4_invalid_consent_blocks_art5_item4 (scope : FactStatus) (cd : ConsentDefenseInput)
    (hrej : consentDefenseRejected.expected cd = .established) :
    civilLiabilityExempt.expected ⟨.negated, .negated, .negated, scope, .negated⟩ cd = .negated := by
  have hv : consentVitiated cd = .established :=
    ((FactStatus.and_eq_established_iff cd.consentClaimed (consentVitiated cd)).mp hrej).2
  exact art4_vitiated_consent_blocks_art5_regardless_of_claimed scope cd hv

/-- 跨条联动对称定理：即使同意抗辩落入第 4 条无效情形，第 5 条第（一）项紧急情形免责仍可独立成立。 -/
theorem art5_emergency_survives_art4_rejection (s2 s3 s4 s5 : FactStatus) (cd : ConsentDefenseInput) :
    civilLiabilityExempt.expected ⟨.established, s2, s3, s4, s5⟩ cd = .established := by
  simp [civilLiabilityExempt, anyStatus, FactStatus.or]

/-- 第 6 条第 3 款：信息处理者主张不承担民事责任的，应当就其行为符合第 5 条规定情形承担举证责任。 -/
@[legal_model]
def exemptionBurdenSatisfied : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := facialRecognitionFamily.source .v2021 (.ordinary 6) "3"
       "信息处理者主张其不承担民事责任的，应当就其行为符合本规定第五条规定的情形承担举证责任。"
     methods := [.literal]
     conclusion := "信息处理者主张第5条免责且完成对应事实举证责任时，举证要求满足；未举证或举证不能时，免责主张缺乏证明支撑。"
     scopeNote := "仅核验信息处理者主张第5条免责时的举证要件，不覆盖第6条第1款一般民事证据规则。"
     externalFacts := ["信息处理者是否提出第5条免责主张、是否就对应情形完成举证。"] },
   fun asserted proved => asserted.and proved⟩

theorem art6p3_unproved_exemption_fails :
    exemptionBurdenSatisfied.expected .established .negated = .negated ∧
    exemptionBurdenSatisfied.expected .established .established = .established := by
  decide

/-- 第 6 条第 3 款完整三态刻画：主张且举证成立时成立；任一被否定时否定；其余未核定情形保持待定。 -/
theorem art6p3_exemption_burden_three_valued (asserted proved : FactStatus) :
    (exemptionBurdenSatisfied.expected asserted proved = .established ↔
      asserted = .established ∧ proved = .established) ∧
    (exemptionBurdenSatisfied.expected asserted proved = .negated ↔
      asserted = .negated ∨ proved = .negated) ∧
    (exemptionBurdenSatisfied.expected asserted proved = .undetermined ↔
      (asserted = .undetermined ∧ proved ≠ .negated) ∨
      (asserted ≠ .negated ∧ proved = .undetermined)) := by
  simp only [exemptionBurdenSatisfied]
  cases asserted <;> cases proved <;> decide

/-! ## 六、第 8 条：财产损害赔偿与合理维权开支（精确整数“分”） -/

/-- 第 8 条：财产损害赔偿与合理维权开支请求（金额统一以“分”计，1 元 = 100 分）。 -/
@[legal_model]
structure DamagesClaim where
  /-- 民法典第 1182 条规定的直接财产损失（分）。 -/
  propertyLossFen : Nat
  /-- 为制止侵权行为支付的调查、取证合理费用（分）。 -/
  investigationAndEvidenceFen : Nat
  /-- 法院根据请求和具体案情酌定计入赔偿范围的合理律师费（分）；`none` 表示未请求或未裁量计入。 -/
  reasonableLawyerFeeFen : Option Nat
  deriving DecidableEq, Repr

/-- 第 8 条：侵害自然人人格权益成立时，可获支持的财产损害赔偿总额（分），
包含财产损失、调查取证合理费用及酌定计入的合理律师费；侵害状态待定时返回 `none` 不静默归零。 -/
@[legal_model]
def recoverablePropertyDamagesFen : LegalModel (FactStatus → DamagesClaim → Option Nat) :=
  ⟨{ source := facialRecognitionFamily.source .v2021 (.ordinary 8) "2"
       "自然人为制止侵权行为所支付的合理开支，可以认定为民法典第一千一百八十二条规定的财产损失。合理开支包括该自然人或者委托代理人对侵权行为进行调查、取证的合理费用。人民法院根据当事人的请求和具体案情，可以将合理的律师费用计算在赔偿范围内。"
     supporting := [⟨facialRecognitionFamily.source .v2021 (.ordinary 8) "1"
       "信息处理者处理人脸信息侵害自然人人格权益造成财产损失，该自然人依据民法典第一千一百八十二条主张财产损害赔偿的，人民法院依法予以支持。",
       .relatedProvision, "第8条第1款确立侵害人脸信息造成财产损失时依民法典第1182条承担财产损害赔偿责任。"⟩]
     methods := [.literal, .systematic]
     conclusion := "侵害成立时，调查取证合理费用计入财产损失，法院酌定支持的合理律师费并入总赔偿额；侵害被否定时为0分，待定时返回none。"
     scopeNote := "仅对已核定的各项合理数额作精确整数加总，不替代法院裁量律师费是否计入或具体合理金额。"
     assumptions := ["金额以整数分（Nat）计，避免浮点误差；未计入律师费以 none 表示。"]
     externalFacts := ["人格权益侵害是否成立、各项财产损失及调查取证费用数额、法院是否裁量计入合理律师费及其数额。"] },
   fun liabilityEstablished claim =>
     match liabilityEstablished with
     | .established =>
       some (claim.propertyLossFen + claim.investigationAndEvidenceFen +
         claim.reasonableLawyerFeeFen.getD 0)
     | .negated => some 0
     | .undetermined => none⟩

theorem art8_damages_formula (c : DamagesClaim) :
    recoverablePropertyDamagesFen.expected .established c =
      some (c.propertyLossFen + c.investigationAndEvidenceFen +
        c.reasonableLawyerFeeFen.getD 0) := rfl

theorem art8_undetermined_not_silently_zero (c : DamagesClaim) :
    recoverablePropertyDamagesFen.expected .undetermined c = none := rfl

theorem art8_negated_liability_zero_damages (c : DamagesClaim) :
    recoverablePropertyDamagesFen.expected .negated c = some 0 := rfl

theorem art8_lawyer_fee_strictly_increases (loss inv fee : Nat) (hfee : 0 < fee) :
    recoverablePropertyDamagesFen.expected .established ⟨loss, inv, none⟩ =
      some (loss + inv) ∧
    recoverablePropertyDamagesFen.expected .established ⟨loss, inv, some fee⟩ =
      some (loss + inv + fee) ∧
    loss + inv < loss + inv + fee := by
  refine ⟨rfl, rfl, ?_⟩
  omega

/-! ## 七、第 9 条：人格权侵害禁令前提要件 -/

/-- 第 9 条：申请采取责令停止有关行为措施（人格权侵害禁令）的三项法定前提。 -/
@[legal_model]
structure InjunctionInput where
  /-- 自然人有证据证明。 -/
  hasEvidence : FactStatus
  /-- 信息处理者正在实施或者即将实施侵害隐私权或其他人格权益的行为。 -/
  ongoingOrImminent : FactStatus
  /-- 不及时制止将使其合法权益受到难以弥补的损害。 -/
  irreparableHarmIfNotStopped : FactStatus
  deriving DecidableEq, Repr

/-- 第 9 条：三项法定前提同时成立时，具备依法作出人格权侵害禁令的法定前提。 -/
@[legal_model]
def injunctionPrerequisitesMet : LegalModel (InjunctionInput → FactStatus) :=
  ⟨{ source := facialRecognitionFamily.source .v2021 (.ordinary 9) "1"
       "自然人有证据证明信息处理者使用人脸识别技术正在实施或者即将实施侵害其隐私权或者其他人格权益的行为，不及时制止将使其合法权益受到难以弥补的损害，向人民法院申请采取责令信息处理者停止有关行为的措施的，人民法院可以根据案件具体情况依法作出人格权侵害禁令。"
     methods := [.literal]
     conclusion := "有证据证明、正在或即将实施侵害、不及时制止将致难以弥补损害三要件缺一不可。"
     scopeNote := "条文表述为“可以根据案件具体情况依法作出”，本模型仅核验三项前提是否齐备，保留法院裁量空间。"
     externalFacts := ["是否具备证据证明、侵害行为是否正在或即将实施、是否将造成难以弥补的损害。"] },
   fun i => FactStatus.all [i.hasEvidence, i.ongoingOrImminent, i.irreparableHarmIfNotStopped]⟩

theorem art9_injunction_iff (i : InjunctionInput) :
    injunctionPrerequisitesMet.expected i = .established ↔
      i.hasEvidence = .established ∧
      i.ongoingOrImminent = .established ∧
      i.irreparableHarmIfNotStopped = .established := by
  simp [injunctionPrerequisitesMet, FactStatus.all_eq_established_iff]

/-! ## 八、第 10 条第 1 款：物业小区唯一刷脸验证方式救济 -/

/-- 第 10 条第 1 款：物业服务企业或其他建筑物管理人以人脸识别为唯一验证方式时的审查输入。 -/
@[legal_model]
structure PropertyAccessInput where
  /-- 相对方为物业服务企业或者其他建筑物管理人。 -/
  isPropertyManager : FactStatus
  /-- 以人脸识别作为出入物业服务区域的唯一验证方式。 -/
  facialIsSoleVerification : FactStatus
  /-- 业主或者物业使用人不同意采用人脸识别。 -/
  residentDisagrees : FactStatus
  /-- 不同意的业主或物业使用人请求提供其他合理验证方式。 -/
  requestsAlternativeMethod : FactStatus
  deriving DecidableEq, Repr

/-- 第 10 条第 1 款：四项要件齐备时，不同意的业主或物业使用人请求提供其他合理验证方式的，人民法院依法予以支持。 -/
@[legal_model]
def propertyAlternativeAccessSupported : LegalModel (PropertyAccessInput → FactStatus) :=
  ⟨{ source := facialRecognitionFamily.source .v2021 (.ordinary 10) "1"
       "物业服务企业或者其他建筑物管理人以人脸识别作为业主或者物业使用人出入物业服务区域的唯一验证方式，不同意的业主或者物业使用人请求其提供其他合理验证方式的，人民法院依法予以支持。"
     methods := [.literal]
     conclusion := "物业或建筑物管理人将人脸识别设为唯一出入验证方式时，不同意业主/使用人请求提供其他合理验证方式应予支持；已提供替代方式时不触发本款。"
     scopeNote := "仅核验第10条第1款替代验证请求权；物业存在第2条侵害行为时的侵权责任由第10条第2款转致第2条处理。"
     externalFacts := ["主体是否为物业或建筑物管理人、人脸识别是否为唯一验证方式、业主或使用人是否不同意并提出替代请求。"] },
   fun p => FactStatus.all
     [p.isPropertyManager, p.facialIsSoleVerification, p.residentDisagrees, p.requestsAlternativeMethod]⟩

theorem art10p1_alternative_access_iff (p : PropertyAccessInput) :
    propertyAlternativeAccessSupported.expected p = .established ↔
      p.isPropertyManager = .established ∧
      p.facialIsSoleVerification = .established ∧
      p.residentDisagrees = .established ∧
      p.requestsAlternativeMethod = .established := by
  simp [propertyAlternativeAccessSupported, FactStatus.all_eq_established_iff]

theorem art10p1_not_triggered_when_alternative_already_provided
    (mgr dis req : FactStatus) :
    propertyAlternativeAccessSupported.expected ⟨mgr, .negated, dis, req⟩ = .negated := by
  cases mgr <;> cases dis <;> cases req <;> decide

/-! ## 九、第 11 条：三类无效格式条款 -/

/-- 第 11 条：合同格式条款中涉及人脸信息授权的无效事由输入。 -/
@[legal_model]
structure StandardClauseInput where
  /-- 信息处理者采用格式条款与自然人订立合同。 -/
  isStandardClause : FactStatus
  /-- 要求自然人授予无期限限制的处理人脸信息权利。 -/
  unlimitedDuration : FactStatus
  /-- 要求自然人授予不可撤销的处理人脸信息权利。 -/
  irrevocable : FactStatus
  /-- 要求自然人授予可任意转授权的处理人脸信息权利。 -/
  arbitrarySublicense : FactStatus
  deriving DecidableEq, Repr

/-- 第 11 条：采用格式条款要求授予无期限限制、不可撤销或可任意转授权等处理权利的，依民法典第 497 条请求确认无效依法支持。 -/
@[legal_model]
def standardClauseInvalid : LegalModel (StandardClauseInput → FactStatus) :=
  ⟨{ source := facialRecognitionFamily.source .v2021 (.ordinary 11) "1"
       "信息处理者采用格式条款与自然人订立合同，要求自然人授予其无期限限制、不可撤销、可任意转授权等处理人脸信息的权利，该自然人依据民法典第四百九十七条请求确认格式条款无效的，人民法院依法予以支持。"
     methods := [.literal]
     conclusion := "属格式条款且包含无期限限制、不可撤销、可任意转授权任一内容时，确认该格式条款无效的请求依法予以支持。"
     scopeNote := "仅覆盖本条明列三类典型内容，不穷尽“等”字涵盖的其他依民法典第497条应认定无效的格式条款。"
     externalFacts := ["争议条款是否属于格式条款、是否包含无期限限制/不可撤销/可任意转授权内容。"] },
   fun s => s.isStandardClause.and
     (anyStatus [s.unlimitedDuration, s.irrevocable, s.arbitrarySublicense])⟩

theorem art11_standard_clause_invalid_iff (s : StandardClauseInput) :
    standardClauseInvalid.expected s = .established ↔
      s.isStandardClause = .established ∧
      (s.unlimitedDuration = .established ∨
       s.irrevocable = .established ∨
       s.arbitrarySublicense = .established) := by
  simp [standardClauseInvalid, FactStatus.and_eq_established_iff,
    anyStatus_cons_established_iff, anyStatus_nil_established_iff]

theorem art11_non_standard_clause_outside_scope (u ir sub : FactStatus) :
    standardClauseInvalid.expected ⟨.negated, u, ir, sub⟩ = .negated := by
  cases u <;> cases ir <;> cases sub <;> decide

/-! ## 十、第 12 条：违约责任与法定删除权（未约定删除不构成抗辩） -/

/-- 第 12 条：信息处理者违约处理人脸信息时，自然人一并请求删除人脸信息的审查输入。 -/
@[legal_model]
structure ContractDeletionInput where
  /-- 信息处理者违反约定处理自然人的人脸信息。 -/
  breachedAgreement : FactStatus
  /-- 自然人请求信息处理者承担违约责任。 -/
  claimsContractLiability : FactStatus
  /-- 自然人请求删除人脸信息。 -/
  requestsDeletion : FactStatus
  /-- 双方合同是否对人脸信息的删除作出约定（用于检验该抗辩不改变删除权结论）。 -/
  contractSpecifiedDeletion : Bool
  deriving DecidableEq, Repr

/-- 第 12 条：违约并请求承担违约责任时一并请求删除人脸信息的，依法支持；
信息处理者以双方未对人脸信息的删除作出约定为由抗辩的，不予支持。 -/
@[legal_model]
def deletionClaimSupported : LegalModel (ContractDeletionInput → FactStatus) :=
  ⟨{ source := facialRecognitionFamily.source .v2021 (.ordinary 12) "1"
       "信息处理者违反约定处理自然人的人脸信息，该自然人请求其承担违约责任的，人民法院依法予以支持。该自然人请求信息处理者承担违约责任时，请求删除人脸信息的，人民法院依法予以支持；信息处理者以双方未对人脸信息的删除作出约定为由抗辩的，人民法院不予支持。"
     methods := [.literal]
     conclusion := "违约处理、请求违约责任与请求删除三要件齐备时，删除请求依法支持，且不因合同未约定删除而受阻。"
     scopeNote := "仅核验违约场景下附带请求删除人脸信息的支持条件及“未约定删除”抗辩的排除，不替代具体违约金或继续履行方式裁量。"
     externalFacts := ["信息处理者是否违反约定处理人脸信息、自然人是否主张违约责任并请求删除。"] },
   fun d => FactStatus.all [d.breachedAgreement, d.claimsContractLiability, d.requestsDeletion]⟩

theorem art12_deletion_claim_iff (d : ContractDeletionInput) :
    deletionClaimSupported.expected d = .established ↔
      d.breachedAgreement = .established ∧
      d.claimsContractLiability = .established ∧
      d.requestsDeletion = .established := by
  simp [deletionClaimSupported, FactStatus.all_eq_established_iff]

/-- 第 12 条核心不变性：合同是否对删除作出约定不影响删除请求是否应予支持。 -/
theorem art12_silence_in_contract_is_no_defense
    (breach claim del : FactStatus) (spec1 spec2 : Bool) :
    deletionClaimSupported.expected ⟨breach, claim, del, spec1⟩ =
      deletionClaimSupported.expected ⟨breach, claim, del, spec2⟩ := rfl

/-! ## 十一、典型场景回归算例（匿名 example） -/

example :
    facialRecognitionFamily.textAt [.v2021] 20210731 = .outsideRecordedPeriods ∧
    facialRecognitionFamily.textAt [.v2021] 20210801 = .unique editionVersion_facial_recognition_rules := by
  decide

example :
    -- 商场非必需强制刷脸消费：同意抗辩被第4条排除，进而阻断第5条第（四）项免责；
    -- 即使未填报 consentClaimed（.negated 或 .undetermined），只要存在第4条捆绑/强制瑕疵仍阻断第5条第（四）项免责
    let coerced : ConsentDefenseInput := ⟨.established, .established, .negated, .negated, .negated⟩
    let coercedUnclaimed : ConsentDefenseInput := ⟨.negated, .established, .negated, .negated, .negated⟩
    let onlyConsent : ExemptionInput := ⟨.negated, .negated, .negated, .established, .negated⟩
    consentDefenseRejected.expected coerced = .established ∧
    civilLiabilityExempt.expected onlyConsent coerced = .negated ∧
    civilLiabilityExempt.expected onlyConsent coercedUnclaimed = .negated := by
  decide

example :
    -- 物业小区将人脸识别设为唯一门禁方式，不同意业主请求提供门禁卡等合理替代方式
    propertyAlternativeAccessSupported.expected
      ⟨.established, .established, .established, .established⟩ = .established ∧
    -- 物业已提供刷卡等替代方式时，不触发第10条第1款
    propertyAlternativeAccessSupported.expected
      ⟨.established, .negated, .established, .established⟩ = .negated := by
  decide

example :
    -- 合同未约定删除人脸信息，违约后自然人请求违约责任并请求删除仍获支持
    deletionClaimSupported.expected ⟨.established, .established, .established, false⟩ = .established ∧
    -- 财产损失 500 元（50000 分）+ 调查取证费 300 元（30000 分）+ 合理律师费 2000 元（200000 分）= 280000 分
    recoverablePropertyDamagesFen.expected .established ⟨50000, 30000, some 200000⟩ = some 280000 := by
  decide

end CnLaw.Semantics.CivilCommercial.PersonalityRights.FacialRecognitionRules
