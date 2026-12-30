import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.CivilCommercial.GeneralProvisions.InvalidConsequences

/-!
# 城镇房屋租赁合同无效时的使用费、装修与扩建

最高人民法院法释〔2009〕11号，经法释〔2020〕17号修正，修正本自 2021-01-01 施行。
https://www.court.gov.cn/zixun/xiangqing/282621.html
限已核定适用本解释的案件。第4条分别核对两项请求。第7、11、12条按实际发生的
单项工程独立调用，第11、12条本身不以无效为必要条件。否定只排除相应规则的触发。
-/

namespace CnLaw.Semantics.CivilCommercial.UrbanLeaseInvalidity

open CnLaw Organization FactStatus InvalidConsequences

/-- 一次核对同一合同。两项请求分别指按约定租金标准请求占有使用费、请求赔偿无效损失。 -/
@[legal_model] structure Claims where
  invalid : FactStatus
  feeAtContractRate : FactStatus
  invalidityDamages : FactStatus

@[legal_model] def claimsRule : LegalModel (Claims → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.pending "urban_house_lease_interp"
         "最高人民法院关于审理城镇房屋租赁合同纠纷案件具体应用法律若干问题的解释",
         "2021-01-01", 4, "1"⟩,
         "房屋租赁合同无效，当事人请求参照合同约定的租金标准支付房屋占有使用费的，人民法院一般应予支持。"⟩
     methods := [.literal]
     conclusion := "分别判断使用费请求的一般支持规则与损失请求的转致规则。"
     scopeNote := "不直接判给租金或损害赔偿，不涉及次承租人逾期腾房。"
     supporting := [⟨⟨⟨.pending "urban_house_lease_interp"
         "最高人民法院关于审理城镇房屋租赁合同纠纷案件具体应用法律若干问题的解释",
         "2021-01-01", 4, "2"⟩,
         "当事人请求赔偿因合同无效受到的损失，人民法院依照民法典第一百五十七条和本解释第七条、第十一条、第十二条的规定处理。"⟩,
         .relatedProvision, "同条第二款另行转致，按具体损失核对。"⟩]
     externalFacts := ["合同无效与否及各项请求内容。"] },
   fun c => (c.invalid.and c.feeAtContractRate, c.invalid.and c.invalidityDamages)⟩

/-- 同一方的一般过错赔偿路径。复用第157条第三分量，合同效力由同一份请求记录提供。 -/
@[legal_model] def generalFault : LegalModel (Claims → ConsequenceFacts → FactStatus) :=
  ⟨{ source := claimsRule.reading.source.atPosition 4 "2"
       "当事人请求赔偿因合同无效受到的损失，人民法院依照民法典第一百五十七条和本解释第七条、第十一条、第十二条的规定处理。"
     methods := [.literal, .systematic]
     conclusion := "损失请求进入转致后，另核一般过错赔偿的适用条件。"
     scopeNote := "仅核一般赔偿，不把特别规则排除一般路径读作免除全部责任。"
     supporting := [⟨art157Consequences.reading.source, .relatedProvision, "民法典第一百五十七条一般过错赔偿。"⟩]
     externalFacts := ["当事人过错、对方因此所受损失、法律另有规定。"] },
   fun c f => (claimsRule.expected c).2.and
     (art157Consequences.expected { f with invalidOrRevoked := c.invalid }).2.2⟩

@[legal_model] structure Decoration where
  consent : FactStatus
  attached : FactStatus
  reuseConsent : FactStatus
  damageByRemoval : FactStatus

@[legal_model] structure Disposition where
  mayTransferAtValue : FactStatus
  mayRemove : FactStatus
  mustRestore : FactStatus
  sharePresentLoss : FactStatus

@[legal_model] def decorationRule : LegalModel (FactStatus → Decoration → Disposition) :=
  ⟨{ source := claimsRule.reading.source.atPosition 7 "1"
       "承租人经出租人同意装饰装修，租赁合同无效时，未形成附合的装饰装修物，出租人同意利用的，可折价归出租人所有；不同意利用的，可由承租人拆除。因拆除造成房屋毁损的，承租人应当恢复原状。"
     methods := [.literal, .systematic]
     conclusion := "同意利用时两款均可折价归出租人。拒绝利用时未附合可拆，已附合按导致无效的过错分担现值损失。"
     scopeNote := "第一款恢复义务按未附合物实际拆除致损判断，独立于能否拆除。折价和分担比例另核。"
     supporting := [⟨claimsRule.reading.source.atPosition 7 "2"
       "已形成附合的装饰装修物，出租人同意利用的，可折价归出租人所有；不同意利用的，由双方各自按照导致合同无效的过错分担现值损失。",
       .relatedProvision, "第二款承接第一款的装修同意及无效前提。"⟩]
     externalFacts := ["合同无效、装修同意、附合、利用同意及拆除致损。"] },
   fun invalid d =>
     let base := invalid.and d.consent
     let loose := base.and d.attached.not
     { mayTransferAtValue := base.and d.reuseConsent
       mayRemove := loose.and d.reuseConsent.not
       mustRestore := loose.and d.damageByRemoval
       sharePresentLoss := (base.and d.attached).and d.reuseConsent.not }⟩

/-- 就一项已发生的装修或扩建分别核对费用、恢复请求、赔偿请求。 -/
@[legal_model] def unauthorized :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := claimsRule.reading.source.atPosition 11 "1"
       "承租人未经出租人同意装饰装修或者扩建发生的费用，由承租人负担。出租人请求承租人恢复原状或者赔偿损失的，人民法院应予支持。"
     methods := [.literal]
     conclusion := "未经同意的费用由承租人负担。分别核对出租人两种备选请求的支持依据。"
     scopeNote := "不推定两种救济可以累加，不计算损失。"
     externalFacts := ["对应施工同意、出租人请求恢复原状、请求赔偿损失。"] },
   fun consent restore damages => (consent.not, consent.not.and restore, consent.not.and damages)⟩

/-- 经同意且无费用处理约定时，依手续区分出租人负担与双方过错分担。 -/
@[legal_model] def extensionRule :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := claimsRule.reading.source.atPosition 12 "1"
       "承租人经出租人同意扩建，但双方对扩建费用的处理没有约定的，人民法院按照下列情形分别处理："
     methods := [.literal]
     conclusion := "合法手续决定扩建造价由出租人负担还是由双方按照过错分担。"
     scopeNote := "有约定则另核，未办理手续不推定双方均摊。"
     supporting := [
       ⟨claimsRule.reading.source.atPosition 12 "1.1" "（一）办理合法建设手续的，扩建造价费用由出租人负担；",
        .relatedProvision, "第一项出租人负担。"⟩,
       ⟨claimsRule.reading.source.atPosition 12 "1.2" "（二）未办理合法建设手续的，扩建造价费用由双方按照过错分担。",
        .relatedProvision, "第二项过错分担。"⟩]
     externalFacts := ["扩建同意、费用处理约定及合法建设手续。"] },
   fun consent agreement lawful =>
     let defaultApplies := consent.and agreement.not
     (defaultApplies.and lawful, defaultApplies.and lawful.not)⟩

/-- 两个充要条件同时确定三态中剩余的待核状态。 -/
@[legal_auxiliary "通用三态证明规格，只比较真值和命题"]
def characterized (v : FactStatus) (yes no : Prop) : Prop :=
  (v = .established ↔ yes) ∧ (v = .negated ↔ no)

@[legal_auxiliary "从任意三态值的成立和排除规格推出待核条件，供各分量证明复用"]
theorem pending_iff {v : FactStatus} {yes no : Prop} (h : characterized v yes no) :
    v = .undetermined ↔ ¬ yes ∧ ¬ no := by
  rw [← h.1, ← h.2]
  cases v <;> decide

theorem claims_exact (c : Claims) :
    characterized (claimsRule.expected c).1
      (c.invalid = .established ∧ c.feeAtContractRate = .established)
      (c.invalid = .negated ∨ c.feeAtContractRate = .negated) ∧
    characterized (claimsRule.expected c).2
      (c.invalid = .established ∧ c.invalidityDamages = .established)
      (c.invalid = .negated ∨ c.invalidityDamages = .negated) := by
  simp [characterized, claimsRule, and_eq_established_iff, and_eq_negated_iff]

theorem general_fault_exact (c : Claims) (f : ConsequenceFacts) :
    characterized (generalFault.expected c f)
      (c.invalid = .established ∧ c.invalidityDamages = .established ∧
       f.specialLawGoverns = .negated ∧ f.hasFault = .established ∧ f.lossCausedByAct = .established)
      (c.invalid = .negated ∨ c.invalidityDamages = .negated ∨
       f.specialLawGoverns = .established ∨ f.hasFault = .negated ∨ f.lossCausedByAct = .negated) := by
  simp only [characterized, generalFault, claimsRule, art157Consequences,
    and_eq_established_iff, and_eq_negated_iff, not_eq_established_iff, not_eq_negated_iff]
  grind

theorem decoration_exact (i : FactStatus) (d : Decoration) :
    let r := decorationRule.expected i d
    let applies := i = .established ∧ d.consent = .established
    let excluded := i = .negated ∨ d.consent = .negated
    characterized r.mayTransferAtValue
      (applies ∧ d.reuseConsent = .established) (excluded ∨ d.reuseConsent = .negated) ∧
    characterized r.mayRemove
      (applies ∧ d.attached = .negated ∧ d.reuseConsent = .negated)
      (excluded ∨ d.attached = .established ∨ d.reuseConsent = .established) ∧
    characterized r.mustRestore
      (applies ∧ d.attached = .negated ∧ d.damageByRemoval = .established)
      (excluded ∨ d.attached = .established ∨ d.damageByRemoval = .negated) ∧
    characterized r.sharePresentLoss
      (applies ∧ d.attached = .established ∧ d.reuseConsent = .negated)
      (excluded ∨ d.attached = .negated ∨ d.reuseConsent = .established) := by
  simp [characterized, decorationRule, and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff, and_assoc, or_assoc]

theorem unauthorized_exact (c r d : FactStatus) :
    let out := unauthorized.expected c r d
    characterized out.1 (c = .negated) (c = .established) ∧
    characterized out.2.1 (c = .negated ∧ r = .established) (c = .established ∨ r = .negated) ∧
    characterized out.2.2 (c = .negated ∧ d = .established) (c = .established ∨ d = .negated) := by
  simp [characterized, unauthorized, and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

theorem extension_exact (c a l : FactStatus) :
    characterized (extensionRule.expected c a l).1
      (c = .established ∧ a = .negated ∧ l = .established)
      (c = .negated ∨ a = .established ∨ l = .negated) ∧
    characterized (extensionRule.expected c a l).2
      (c = .established ∧ a = .negated ∧ l = .negated)
      (c = .negated ∨ a = .established ∨ l = .established) := by
  simp [characterized, extensionRule, and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff, and_assoc, or_assoc]

/-- 同一扩建不能既因擅自施工而自负，又依第十二条由出租人负担或按过错分担。 -/
theorem unauthorized_excludes_defaults (c a l r d : FactStatus)
    (h : (unauthorized.expected c r d).1 = .established) :
    extensionRule.expected c a l = (.negated, .negated) := by
  have hc := (unauthorized_exact c r d).1.1.mp h
  simp [extensionRule, hc, negated_and]

/-- 错把手续未查清当作未办理，会凭空触发过错分担。 -/
theorem missing_permit_evidence_changes_result :
    extensionRule.expected .established .negated .undetermined = (.undetermined, .undetermined) ∧
    extensionRule.expected .established .negated .negated = (.negated, .established) ∧
    ¬ ∀ l, (extensionRule.expected .established .negated l).2 = .established ↔
      l ≠ .established := by
  refine ⟨by decide, by decide, fun h => ?_⟩
  have wrong := (h .undetermined).mpr (by decide)
  contradiction

/-- 手续待核时，两项都待核恰要求尚未排除同意且尚未确认有约定。 -/
theorem both_allocations_pending_iff (c a l : FactStatus) :
    ((extensionRule.expected c a l).1 = .undetermined ∧
     (extensionRule.expected c a l).2 = .undetermined) ↔
      c ≠ .negated ∧ a ≠ .established ∧ l = .undetermined := by
  rw [pending_iff (extension_exact c a l).1, pending_iff (extension_exact c a l).2]
  cases l <;> simp <;> grind

/-- 不能从拆除权限待核推出恢复义务也待核。固定未附合且已拆除致损。 -/
theorem removal_pending_restoration_established :
    let r := decorationRule.expected .established
      ⟨.established, .negated, .undetermined, .established⟩
    r.mayRemove = .undetermined ∧ r.mustRestore = .established ∧
      r.mustRestore ≠ r.mayRemove := by
  decide

end CnLaw.Semantics.CivilCommercial.UrbanLeaseInvalidity
