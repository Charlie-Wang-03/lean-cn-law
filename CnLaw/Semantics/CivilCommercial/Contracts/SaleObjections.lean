import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 买卖合同检验异议、逾期与翻悔

《最高人民法院关于审理买卖合同纠纷案件适用法律问题的解释》2020年12月23日修正，
修正本自2021年1月1日起施行。第12条第2款、第13条、第14条，见 corpus/sale_contract_interp.md。
仅在已确定适用本版时，分辨三种不予支持事由。事由否定不能推出相反裁判。

日期用同一日历上的自然日序号，末日计入。外部先依第12条第1款综合认定合理期限，
按民法典第621、622条核清起算事实、过短约定的适用范围、法定下限和最终末日。
缺证用 none，不以固定天数估算年限。按同一项数量或质量争议单独输入，不能跨瑕疵借用通知。
-/

namespace CnLaw.Semantics.SaleObjections

open CnLaw CnLaw.Organization

/-- 严格晚于。日期或先后顺序不明均留待查明。 -/
@[legal_auxiliary "仅比较同一时间尺度的两个可缺序号"] def afterPoint
    (event limit : Option Nat) : FactStatus :=
  match event, limit with
  | some x, some y => if y < x then .established else .negated
  | _, _ => .undetermined

@[legal_auxiliary "序号比较的三种返回值"]
theorem after_point_spec (x y : Option Nat) :
    (afterPoint x y = .established ↔ ∃ a b, x = some a ∧ y = some b ∧ b < a) ∧
    (afterPoint x y = .negated ↔ ∃ a b, x = some a ∧ y = some b ∧ a ≤ b) ∧
    (afterPoint x y = .undetermined ↔ x = none ∨ y = none) := by
  cases x <;> cases y <;> simp [afterPoint] <;> split <;> simp_all

/-- 无适用的约定检验期限时，分别核对个案合理期限和收货起二年的上限。
firstDay 为首次提出该不符的日期，已核实此前无通知时可取首次主张日。
reasonableEnd 从发现或应当发现起核定，尚未套用二年上限。
twoYearEnd 从收货起算，不叠加诉讼时效中止、中断或延长。 -/
@[legal_model] def reasonableLate :
    LegalModel (Option Nat → Option Nat → Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "sale_contract_interp", "2020-12-23", .ordinary 12, "2"⟩
                 quotation := "民法典第六百二十一条第二款规定的“二年”是最长的合理期限。该期限为不变期间，不适用诉讼时效中止、中断或者延长的规定。" }
     methods := [.literal, .systematic]
     conclusion := "超过个案合理期限或超过适用的二年上限即逾期。有质量保证期时排除二年上限。"
     scopeNote := "仅核验第14条明列期限。质保期自身届满的效力另查。"
     supporting := [{ source := { provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 621, "2"⟩
                                  quotation := "当事人没有约定检验期限的，买受人应当在发现或者应当发现标的物的数量或者质量不符合约定的合理期限内通知出卖人。买受人在合理期限内未通知或者自收到标的物之日起二年内未通知出卖人的，视为标的物的数量或者质量符合约定；但是，对标的物有质量保证期的，适用质量保证期，不适用该二年的规定。" }
                      role := .relatedProvision
                      scopeNote := "分别确定起算点及二年上限的适用范围。" }]
     externalFacts := ["首次异议日、法院依诚信原则认定的合理期限末日、收货满二年末日、是否有质量保证期。"] },
   fun firstDay reasonableEnd twoYearEnd warranty =>
     (afterPoint firstDay reasonableEnd).or
       (warranty.not.and (afterPoint firstDay twoYearEnd))⟩

theorem reasonable_late_iff (d r t : Option Nat) (w : FactStatus) :
    (reasonableLate.expected d r t w = .established ↔
      afterPoint d r = .established ∨ w = .negated ∧ afterPoint d t = .established) ∧
    (reasonableLate.expected d r t w = .negated ↔
      afterPoint d r = .negated ∧ (w = .established ∨ afterPoint d t = .negated)) := by
  simp [reasonableLate, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

/-- 在二年末日以内也不能补出未知的合理期限。超过二年后，质保期是否存在才会改变这一上限。 -/
theorem cap_boundary (t : Nat) (w : FactStatus) :
    reasonableLate.expected (some t) none (some t) w = .undetermined ∧
    reasonableLate.expected (some (t+1)) (some (t+1)) (some t) w = w.not ∧
    reasonableLate.expected (some (t+1)) (some t) none w = .established := by
  cases w <;> simp [reasonableLate, afterPoint, FactStatus.not, FactStatus.and, FactStatus.or]

/-- 第13条。各理由指卖方实际援引的理由，保留“等”的同类情形。
objectionDay 为已提出异议的日期，reasonableEnd 为适用上限处理后的合理期限末日。 -/
@[legal_model] structure WaiverPlea where
  objectionMade : FactStatus
  objectionDay : Option Nat
  reasonableEnd : Option Nat
  sellerPleadsWaiver : FactStatus
  citesPayment : FactStatus
  citesDebtConfirmation : FactStatus
  citesUse : FactStatus
  citesSimilarGround : FactStatus
  contraryAgreement : FactStatus

@[legal_model] def rejectWaiver : LegalModel (WaiverPlea → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "sale_contract_interp", "2020-12-23", .ordinary 13, "1"⟩
                 quotation := "买受人在合理期限内提出异议，出卖人以买受人已经支付价款、确认欠款数额、使用标的物等为由，主张买受人放弃异议的，人民法院不予支持，但当事人另有约定的除外。" }
     methods := [.literal]
     conclusion := "合理期限内已异议，出卖人据付款、确认欠款数额、使用等主张放弃的，除另有约定外不予支持。"
     scopeNote := "须有提出异议的事实。存在另约时须另审其内容和效力。"
     externalFacts := ["提出异议及日期、合理期限、放弃主张及所据行为、同类性、另约适用性。"] },
   fun p => p.objectionMade.and ((afterPoint p.objectionDay p.reasonableEnd).not.and
     (p.sellerPleadsWaiver.and ((p.citesPayment.or (p.citesDebtConfirmation.or
       (p.citesUse.or p.citesSimilarGround))).and p.contraryAgreement.not)))⟩

theorem waiver_iff (p : WaiverPlea) :
    rejectWaiver.expected p = .established ↔
      p.objectionMade = .established ∧ afterPoint p.objectionDay p.reasonableEnd = .negated ∧ p.sellerPleadsWaiver = .established ∧
      (p.citesPayment = .established ∨ p.citesDebtConfirmation = .established ∨
       p.citesUse = .established ∨ p.citesSimilarGround = .established) ∧
      p.contraryAgreement = .negated := by
  simp only [rejectWaiver, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff]

theorem waiver_negated_iff (p : WaiverPlea) :
    rejectWaiver.expected p = .negated ↔
      p.objectionMade = .negated ∨ afterPoint p.objectionDay p.reasonableEnd = .established ∨ p.sellerPleadsWaiver = .negated ∨
      (p.citesPayment = .negated ∧ p.citesDebtConfirmation = .negated ∧
       p.citesUse = .negated ∧ p.citesSimilarGround = .negated) ∨
      p.contraryAgreement = .established := by
  simp only [rejectWaiver, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff]

theorem payment_on_last_day (n : Nat) (agreement : FactStatus) :
    rejectWaiver.expected ⟨.established, some n, some n, .established, .established, .negated,
      .negated, .negated, agreement⟩ = agreement.not := by
  cases agreement <;> simp [rejectWaiver, afterPoint, FactStatus.not, FactStatus.and, FactStatus.or]

/-- 第14条第1款。就该瑕疵是否适用约定检验期限尚有疑问时，
分别输入两个分支下的候选末日。首次主张日期不以起诉日替代。 -/
@[legal_model] structure BuyerPlea where
  firstDay : Option Nat
  inspectionApplies : FactStatus
  inspectionEnd : Option Nat
  reasonableEnd : Option Nat
  twoYearEnd : Option Nat
  warranty : FactStatus
  sellerKnew : FactStatus
  sellerShouldKnow : FactStatus
  claimsQuantity : FactStatus
  claimsQuality : FactStatus

/-- 在互斥的候选事实之间取共同结果。 -/
@[legal_auxiliary "三态选择器仅合并同值分支，不判断何种期限应适用"] def selectStatus
    (condition yes no : FactStatus) : FactStatus :=
  match condition with
  | .established => yes
  | .negated => no
  | .undetermined => if yes = no then yes else .undetermined

@[legal_auxiliary "互斥分支合并的逻辑规格"]
theorem select_spec (c a b : FactStatus) :
    (selectStatus c a b = .established ↔
      (c = .negated ∨ a = .established) ∧ (c = .established ∨ b = .established)) ∧
    (selectStatus c a b = .negated ↔
      (c = .negated ∨ a = .negated) ∧ (c = .established ∨ b = .negated)) := by
  cases c <;> cases a <;> cases b <;> decide

@[legal_model] def rejectBuyer : LegalModel (BuyerPlea → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "sale_contract_interp", "2020-12-23", .ordinary 14, "1"⟩
                 quotation := "民法典第六百二十一条规定的检验期限、合理期限、二年期限经过后，买受人主张标的物的数量或者质量不符合约定的，人民法院不予支持。" }
     methods := [.literal, .systematic]
     conclusion := "就首次逾期提出的数量或质量不符主张，出卖人知道或应当知道不符时排除通知时间限制。"
     scopeNote := "按通知时间审查，不把已及时异议后才起诉视作迟延通知。"
     supporting := [
       { source := { provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 621, "1"⟩
                     quotation := "当事人约定检验期限的，买受人应当在检验期限内将标的物的数量或者质量不符合约定的情形通知出卖人。买受人怠于通知的，视为标的物的数量或者质量符合约定。" }
         role := .relatedProvision
         scopeNote := "已核定适用的约定检验期限优先。" },
       { source := reasonableLate.reading.source
         role := .relatedProvision
         scopeNote := "无适用约定时分别审查合理期限与二年上限，依第621条第2款考虑质保期。" },
       { source := { provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 621, "3"⟩
                     quotation := "出卖人知道或者应当知道提供的标的物不符合约定的，买受人不受前两款规定的通知时间的限制。" }
         role := .relatedProvision
         scopeNote := "知道与应当知道任一成立即可排除前两款通知时间限制。" }]
     externalFacts := ["买方主张内容、首次提出时间、约定适用性、各末日、质保期、卖方知情与应知情况。"] },
   fun p => (p.claimsQuantity.or p.claimsQuality).and
     ((p.sellerKnew.or p.sellerShouldKnow).not.and
       (selectStatus p.inspectionApplies (afterPoint p.firstDay p.inspectionEnd)
         (reasonableLate.expected p.firstDay p.reasonableEnd p.twoYearEnd p.warranty)))⟩

theorem buyer_iff (p : BuyerPlea) :
    rejectBuyer.expected p = .established ↔
      (p.claimsQuantity = .established ∨ p.claimsQuality = .established) ∧
      (p.sellerKnew = .negated ∧ p.sellerShouldKnow = .negated) ∧
      (p.inspectionApplies = .negated ∨ afterPoint p.firstDay p.inspectionEnd = .established) ∧
      (p.inspectionApplies = .established ∨ afterPoint p.firstDay p.reasonableEnd = .established ∨
        p.warranty = .negated ∧ afterPoint p.firstDay p.twoYearEnd = .established) := by
  simp only [rejectBuyer, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.or_eq_negated_iff,
    (select_spec ..).1, (reasonable_late_iff ..).1]

theorem buyer_negated_iff (p : BuyerPlea) :
    rejectBuyer.expected p = .negated ↔
      (p.claimsQuantity = .negated ∧ p.claimsQuality = .negated) ∨
      (p.sellerKnew = .established ∨ p.sellerShouldKnow = .established) ∨
      (p.inspectionApplies = .negated ∨ afterPoint p.firstDay p.inspectionEnd = .negated) ∧
      (p.inspectionApplies = .established ∨ afterPoint p.firstDay p.reasonableEnd = .negated ∧
        (p.warranty = .established ∨ afterPoint p.firstDay p.twoYearEnd = .negated)) := by
  simp only [rejectBuyer, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.or_eq_established_iff,
    (select_spec ..).2, (reasonable_late_iff ..).2]

/-- 同一异议比检验末日晚一天，恰在合理期限末日。适用依据待核时不能任选一条。 -/
theorem conflicting_ends (n : Nat) (applies : FactStatus) :
    rejectBuyer.expected ⟨some (n+1), applies, some n, some (n+1), none, .established,
      .negated, .negated, .established, .negated⟩ = applies := by
  cases applies <;> simp [rejectBuyer, selectStatus, reasonableLate, afterPoint,
    FactStatus.not, FactStatus.and, FactStatus.or]

/-- 仅凭逾期即拒绝买方主张的规则，在任意逾期幅度下都可能出错。 -/
theorem lateness_alone_fails (n extra : Nat) (knowledge : FactStatus) :
    rejectBuyer.expected ⟨some (n+extra+1), .established, some n, none, none, .undetermined,
      .negated, knowledge, .negated, .established⟩ = knowledge.not := by
  have h : n < n + extra + 1 := Nat.lt_succ_of_le (Nat.le_add_right n extra)
  cases knowledge <;> simp [rejectBuyer, selectStatus, afterPoint, h,
    FactStatus.not, FactStatus.and, FactStatus.or]

/-- 第14条第2款。以同一争议内的事件序号识别严格先后，同日可有先后。
日期精度不足以排序时至少一项取 none。序号仅记事件，不代替自愿性和翻悔理由。 -/
@[legal_model] def rejectRetraction :
    LegalModel (Option Nat → Option Nat → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "sale_contract_interp", "2020-12-23", .ordinary 14, "2"⟩
                 quotation := "出卖人自愿承担违约责任后，又以上述期限经过为由翻悔的，人民法院不予支持。" }
     methods := [.literal, .systematic]
     conclusion := "出卖人自愿承担违约责任在先，又援引前款期限经过翻悔的，不支持该翻悔。"
     scopeNote := "核查翻悔所据理由，不以买方主张已被法院驳回为前提，不处理其他翻悔理由。"
     supporting := [{ source := rejectBuyer.reading.source
                      role := .relatedProvision
                      scopeNote := "上述期限指第1款所列期限。" }]
     externalFacts := ["担责与翻悔的事件顺序、自愿担责事实、是否以该项期限经过为由翻悔。"] },
   fun assumed retracted voluntary citesExpiry =>
     voluntary.and (citesExpiry.and (afterPoint retracted assumed))⟩

theorem retraction_iff (a b : Option Nat) (v e : FactStatus) :
    (rejectRetraction.expected a b v e = .established ↔
      v = .established ∧ e = .established ∧ ∃ i j, a = some i ∧ b = some j ∧ i < j) ∧
    (rejectRetraction.expected a b v e = .negated ↔
      v = .negated ∨ e = .negated ∨ ∃ i j, a = some i ∧ b = some j ∧ j ≤ i) := by
  simp only [rejectRetraction, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, (after_point_spec b a).1, (after_point_spec b a).2.1]
  cases a <;> cases b <;> simp

theorem retraction_order (n : Nat) (v : FactStatus) :
    rejectRetraction.expected (some n) (some (n+1)) v .established = v ∧
    rejectRetraction.expected (some (n+1)) (some n) v .established = .negated ∧
    rejectRetraction.expected (some n) none .established .established = .undetermined := by
  have h : ¬ n + 1 < n := Nat.not_lt_of_ge (Nat.le_succ n)
  cases v <;> simp [rejectRetraction, afterPoint, h, FactStatus.and]

/-- 即使买方迟报短交，卖方自愿担责后仍不能仅凭同一期限经过翻悔。
把翻悔结论反接成买方逾期事由的否定，会在任意检验末日给出相反答案。 -/
theorem both_pleas_fail (n i : Nat) :
    let buyer := rejectBuyer.expected ⟨some (n+1), .established, some n, none, none,
      .undetermined, .negated, .negated, .established, .negated⟩
    let seller := rejectRetraction.expected (some i) (some (i+1)) .established .established
    buyer = .established ∧ seller = .established ∧ seller ≠ buyer.not := by
  simp [rejectBuyer, selectStatus, rejectRetraction, afterPoint,
    FactStatus.not, FactStatus.and, FactStatus.or]

theorem provision_locations :
    [reasonableLate.provision, rejectWaiver.provision, rejectBuyer.provision,
      rejectRetraction.provision] =
    [⟨.registered "sale_contract_interp", "2020-12-23", .ordinary 12, "2"⟩,
     ⟨.registered "sale_contract_interp", "2020-12-23", .ordinary 13, "1"⟩,
     ⟨.registered "sale_contract_interp", "2020-12-23", .ordinary 14, "1"⟩,
     ⟨.registered "sale_contract_interp", "2020-12-23", .ordinary 14, "2"⟩] := by
  decide

/-- 四处主引文的期限属性、事由要件与裁判效果。列举的是规范要素，
不把并列的备选理由解释为共同必要条件，亦不替代各函数的三态判断。 -/
@[legal_model, legal_non_action]
inductive ObjectionElement where
  | twoYearReference | maximumReasonablePeriod | fixedPeriod
  | noSuspension | noInterruption | noExtension
  | timelyObjection | sellerReliance | paymentGround | debtAmountGround
  | useGround | comparableGrounds | waiverPlea | waiverRejected | agreementException
  | noticePeriodReference | inspectionPeriod | reasonablePeriod | twoYearPeriod
  | applicablePeriodExpired | buyerPlea | quantityIssue | alternativeQualityIssue
  | nonconformity | buyerPleaRejected
  | voluntaryLiability | subsequentExpiryGround | retraction | retractionRejected
  deriving DecidableEq, Repr

@[legal_model] def capElements : LegalModel (List ObjectionElement) :=
  reasonableLate.withExpected
    [.twoYearReference, .maximumReasonablePeriod, .fixedPeriod,
     .noSuspension, .noInterruption, .noExtension]

@[legal_model] def capMapping : LegalModel.EnumerationMapping capElements :=
  capElements.mapAtoms
    [("民法典第六百二十一条第二款规定的“二年”", .twoYearReference),
     ("是最长的合理期限。", .maximumReasonablePeriod),
     ("该期限为不变期间，", .fixedPeriod),
     ("不适用诉讼时效中止、", .noSuspension),
     ("中断", .noInterruption),
     ("或者延长的规定。", .noExtension)]

@[legal_model] def waiverElements : LegalModel (List ObjectionElement) :=
  rejectWaiver.withExpected
    [.timelyObjection, .sellerReliance, .paymentGround, .debtAmountGround,
     .useGround, .comparableGrounds, .waiverPlea, .waiverRejected, .agreementException]

@[legal_model] def waiverMapping : LegalModel.EnumerationMapping waiverElements :=
  waiverElements.mapAtoms
    [("买受人在合理期限内提出异议，", .timelyObjection),
     ("出卖人以", .sellerReliance),
     ("买受人已经支付价款、", .paymentGround),
     ("确认欠款数额、", .debtAmountGround),
     ("使用标的物", .useGround),
     ("等为由，", .comparableGrounds),
     ("主张买受人放弃异议的，", .waiverPlea),
     ("人民法院不予支持，", .waiverRejected),
     ("但当事人另有约定的除外。", .agreementException)]

@[legal_model] def buyerElements : LegalModel (List ObjectionElement) :=
  rejectBuyer.withExpected
    [.noticePeriodReference, .inspectionPeriod, .reasonablePeriod, .twoYearPeriod,
     .applicablePeriodExpired, .buyerPlea, .quantityIssue, .alternativeQualityIssue,
     .nonconformity, .buyerPleaRejected]

@[legal_model] def buyerMapping : LegalModel.EnumerationMapping buyerElements :=
  buyerElements.mapAtoms
    [("民法典第六百二十一条规定的", .noticePeriodReference),
     ("检验期限、", .inspectionPeriod),
     ("合理期限、", .reasonablePeriod),
     ("二年期限", .twoYearPeriod),
     ("经过后，", .applicablePeriodExpired),
     ("买受人主张标的物的", .buyerPlea),
     ("数量", .quantityIssue),
     ("或者质量", .alternativeQualityIssue),
     ("不符合约定的，", .nonconformity),
     ("人民法院不予支持。", .buyerPleaRejected)]

@[legal_model] def retractionElements : LegalModel (List ObjectionElement) :=
  rejectRetraction.withExpected
    [.voluntaryLiability, .subsequentExpiryGround, .retraction, .retractionRejected]

@[legal_model] def retractionMapping : LegalModel.EnumerationMapping retractionElements :=
  retractionElements.mapAtoms
    [("出卖人自愿承担违约责任后，", .voluntaryLiability),
     ("又以上述期限经过为由", .subsequentExpiryGround),
     ("翻悔的，", .retraction),
     ("人民法院不予支持。", .retractionRejected)]

/-- 每组词项依原序还原本款主引文，包括连接词、例外与标点。 -/
theorem mapping_quotations :
    String.join capMapping.terms = reasonableLate.quotation ∧
    String.join waiverMapping.terms = rejectWaiver.quotation ∧
    String.join buyerMapping.terms = rejectBuyer.quotation ∧
    String.join retractionMapping.terms = rejectRetraction.quotation := by
  decide +kernel

open CnLaw.LawSource in
/-- 逐位核对二年上限和买方主张的支持依据，含款号、版别及越界空位。 -/
theorem supporting_locations (i : Nat) :
    (reasonableLate.supporting.map (·.provision))[i]? =
      ([⟨.registered "cn_03_001", "2020-05-28", .ordinary 621, "2"⟩] : List Provision)[i]? ∧
    (rejectBuyer.supporting.map (·.provision))[i]? =
      ([⟨.registered "cn_03_001", "2020-05-28", .ordinary 621, "1"⟩,
        ⟨.registered "sale_contract_interp", "2020-12-23", .ordinary 12, "2"⟩,
        ⟨.registered "cn_03_001", "2020-05-28", .ordinary 621, "3"⟩] : List Provision)[i]? := by
  constructor <;> rfl

end CnLaw.Semantics.SaleObjections
