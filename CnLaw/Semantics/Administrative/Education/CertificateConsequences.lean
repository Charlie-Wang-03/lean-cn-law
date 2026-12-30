import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 教育法第八十二条 证书无效、收回或没收、撤销与假证责任
2021-04-29 第三次修正，2021-04-30 施行。2026-12-29 核对教育部公布文本。
https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html

每次只核同一份学位证书、学历证书或其他学业证书。各款可以涉及不同的人。
事实不明或证据冲突保留待核，否定只排除所问路径。以下例子均为合成输入。
-/

namespace CnLaw.Semantics.Administrative.Education.CertificateConsequences
open CnLaw CnLaw.Organization

@[legal_source] def issuerText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 82) "1"
    "学校或者其他教育机构违反本法规定，颁发学位证书、学历证书或者其他学业证书的，由教育行政部门或者其他有关行政部门宣布证书无效，责令收回或者予以没收；有违法所得的，没收违法所得；情节严重的，责令停止相关招生资格一年以上三年以下，直至撤销招生资格、颁发证书资格；对直接负责的主管人员和其他直接责任人员，依法给予处分。"

@[legal_source] def supplyText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 82) "2"
    "前款规定以外的任何组织或者个人制造、销售、颁发假冒学位证书、学历证书或者其他学业证书，构成违反治安管理行为的，由公安机关依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。"

@[legal_source] def holderText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 82) "3"
    "以作弊、剽窃、抄袭等欺诈行为或者其他不正当手段获得学位证书、学历证书或者其他学业证书的，由颁发机构撤销相关证书。购买、使用假冒学位证书、学历证书或者其他学业证书，构成违反治安管理行为的，由公安机关依法给予治安管理处罚。"

/-! ## 第一款 教育行政部门或者其他有关行政部门处理违规颁证 -/

@[legal_model] structure Issuance where
  educationBody : FactStatus
  issued : FactStatus
  contraryToEducationLaw : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def invalidityDeclaration : LegalModel (Issuance → FactStatus) :=
  ⟨{ source := issuerText, methods := [.literal]
     conclusion := "学校或其他教育机构违反教育法颁证，主管部门应宣布该证书无效。"
     scopeNote := "触发处理义务不表示已经作出决定。具体职权及特别法的适用另核。"
     assumptions := ["只核同一机构的同一颁证行为。"]
     externalFacts := ["主体资格、实际颁证、该行为违反教育法的认定及依据。"] },
    fun f => f.educationBody.and (f.issued.and f.contraryToEducationLaw)⟩

theorem declaration_iff (f : Issuance) :
    (invalidityDeclaration.expected f = .established ↔
      f.educationBody = .established ∧ f.issued = .established ∧ f.contraryToEducationLaw = .established) ∧
    (invalidityDeclaration.expected f = .negated ↔
      f.educationBody = .negated ∨ f.issued = .negated ∨ f.contraryToEducationLaw = .negated) := by
  simp only [invalidityDeclaration, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

/-- 三项分别记录有权部门对该证书已经作出的处理。收回一项核有无命令。 -/
@[legal_model] structure Disposition where
  declaredInvalid : FactStatus
  recallOrdered : FactStatus
  certificateConfiscated : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def dispositionGap : LegalModel (Issuance → Disposition → FactStatus) :=
  ⟨{ source := issuerText, methods := [.literal]
     conclusion := "违规颁证成立时，未宣布无效或既未责令收回也未没收证书，均有处理缺口。"
     scopeNote := "只核这两层处理是否齐备，不评价先后顺序、迟延、同时采取措施的合法性或收回命令的执行。"
     assumptions := ["在同一核查时点检查。没收违法所得不能充当没收证书。"]
     externalFacts := ["有权部门宣布无效、责令收回及没收该证书的记录。"] },
    fun f d => (invalidityDeclaration.expected f).and
      (d.declaredInvalid.and (d.recallOrdered.or d.certificateConfiscated)).not⟩

theorem disposition_gap_iff (f : Issuance) (d : Disposition) :
    (dispositionGap.expected f d = .established ↔
      invalidityDeclaration.expected f = .established ∧
      (d.declaredInvalid = .negated ∨ d.recallOrdered = .negated ∧ d.certificateConfiscated = .negated)) ∧
    (dispositionGap.expected f d = .negated ↔
      invalidityDeclaration.expected f = .negated ∨ d.declaredInvalid = .established ∧
        (d.recallOrdered = .established ∨ d.certificateConfiscated = .established)) := by
  simp only [dispositionGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

theorem missing_recall_record (f : Issuance) (h : invalidityDeclaration.expected f = .established) :
    dispositionGap.expected f ⟨.established, .undetermined, .negated⟩ = .undetermined ∧
    dispositionGap.expected f ⟨.established, .undetermined, .established⟩ = .negated ∧
    dispositionGap.expected f ⟨.negated, .undetermined, .established⟩ = .established := by
  simp only [dispositionGap, h]
  decide

/-- 有无违法所得与情节是否严重分开举证，两者均针对同一颁证行为。 -/
@[legal_model] structure Circumstances where
  proceeds : FactStatus
  serious : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def additionalMeasures :
    LegalModel (Issuance → Circumstances → FactStatus × FactStatus) :=
  ⟨{ source := issuerText, methods := [.literal]
     conclusion := "第一项核没收违法所得。第二项核情节严重时责令停止相关招生资格一年以上三年以下，直至撤销招生资格、颁发证书资格的处理范围。"
     scopeNote := "没收所得不要求情节严重，资格处理也不要求有所得。具体措施另核，不从严重直接选定撤销。"
     assumptions := ["所得归属及与违规颁证的联系须按同案查明。"]
     externalFacts := ["有无此次违法所得、情节是否严重。"] },
    fun f c => ((invalidityDeclaration.expected f).and c.proceeds,
                (invalidityDeclaration.expected f).and c.serious)⟩

theorem proceeds_iff (f : Issuance) (c : Circumstances) :
    ((additionalMeasures.expected f c).1 = .established ↔
      invalidityDeclaration.expected f = .established ∧ c.proceeds = .established) ∧
    ((additionalMeasures.expected f c).1 = .negated ↔
      invalidityDeclaration.expected f = .negated ∨ c.proceeds = .negated) :=
  ⟨FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_negated_iff _ _⟩

theorem qualification_iff (f : Issuance) (c : Circumstances) :
    ((additionalMeasures.expected f c).2 = .established ↔
      invalidityDeclaration.expected f = .established ∧ c.serious = .established) ∧
    ((additionalMeasures.expected f c).2 = .negated ↔
      invalidityDeclaration.expected f = .negated ∨ c.serious = .negated) :=
  ⟨FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_negated_iff _ _⟩

theorem separate_measures (f : Issuance) (h : invalidityDeclaration.expected f = .established)
    (c : Circumstances) :
    additionalMeasures.expected f c = (c.proceeds, c.serious) := by
  simp only [additionalMeasures, h]
  obtain ⟨p, s⟩ := c
  cases p <;> cases s <;> rfl

@[legal_model] def discipline : LegalModel (Issuance → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := issuerText, methods := [.literal]
     conclusion := "对违规颁证中直接负责的主管人员和其他直接责任人员依法给予处分。"
     scopeNote := "逐人核身份和责任，不从任职推定直接责任，不选择处分种类。"
     assumptions := ["两类责任身份针对同一人。"]
     externalFacts := ["直接负责的主管人员、其他直接责任人员的分别认定。"] },
    fun f supervisor other => (invalidityDeclaration.expected f).and (supervisor.or other)⟩

theorem discipline_iff (f : Issuance) (s o : FactStatus) :
    (discipline.expected f s o = .established ↔
      invalidityDeclaration.expected f = .established ∧ (s = .established ∨ o = .established)) ∧
    (discipline.expected f s o = .negated ↔
      invalidityDeclaration.expected f = .negated ∨ s = .negated ∧ o = .negated) := by
  simp only [discipline, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

/-- 仅核选择停止相关招生资格时的期限。参数是外部按同一起算基准确定的日序。 -/
@[legal_model] def suspensionWithinBounds :
    LegalModel (Nat → Nat → Option Nat → FactStatus) :=
  ⟨{ source := issuerText, methods := [.literal]
     conclusion := "拟定期限届满日不得早于一年届满日或晚于三年届满日，两端均含。"
     scopeNote := "只判断停止相关招生资格的期限幅度，不套用于撤销。未提供终点或界限次序异常时待核。"
     assumptions := ["各届满日已按适用规则换算到可比较的同一日序，起算及历法计算在模型外。"]
     externalFacts := ["满一年、满三年和拟定期限的届满日序。"] },
    fun first third proposed =>
      match proposed with
      | none => .undetermined
      | some day =>
        if first < third then
          if first ≤ day ∧ day ≤ third then .established else .negated
        else .undetermined⟩

theorem suspension_bounds (a b day : Nat) :
    (suspensionWithinBounds.expected a b (some day) = .established ↔
      a < b ∧ a ≤ day ∧ day ≤ b) ∧
    (suspensionWithinBounds.expected a b (some day) = .negated ↔
      a < b ∧ (day < a ∨ b < day)) ∧
    (suspensionWithinBounds.expected a b (some day) = .undetermined ↔ b ≤ a) ∧
    suspensionWithinBounds.expected a b none = .undetermined := by
  by_cases h : a < b
  · by_cases t : a ≤ day ∧ day ≤ b
    · simp [suspensionWithinBounds, h, t, Nat.not_lt.mpr t.1, Nat.not_lt.mpr t.2, Nat.not_le.mpr h]
    · have out : day < a ∨ b < day := by omega
      simp [suspensionWithinBounds, h, t, out, Nat.not_le.mpr h]
  · simp [suspensionWithinBounds, h, Nat.le_of_not_gt h]

/-! ## 第二款 假证的制造、销售、颁发 -/

@[legal_model] structure Supply where
  outsideFirstParagraph : FactStatus
  counterfeit : FactStatus
  made : FactStatus
  sold : FactStatus
  issued : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def counterfeitSupply : LegalModel (Supply → FactStatus) :=
  ⟨{ source := supplyText, methods := [.literal]
     conclusion := "前款规定以外的组织或个人制造、销售、颁发假证，任一行为均可满足第二款的行为条件。"
     scopeNote := "本项仅筛查主体范围、客体和行为。第一款缺证不能证明属于前款规定以外。"
     assumptions := ["对同一组织或个人和同一证件核查。"]
     externalFacts := ["前款规定以外的认定、假冒性质及各行为归属。"] },
    fun f => f.outsideFirstParagraph.and
      (f.counterfeit.and (f.made.or (f.sold.or f.issued)))⟩

theorem supply_iff (f : Supply) :
    (counterfeitSupply.expected f = .established ↔
      f.outsideFirstParagraph = .established ∧ f.counterfeit = .established ∧
      (f.made = .established ∨ f.sold = .established ∨ f.issued = .established)) ∧
    (counterfeitSupply.expected f = .negated ↔
      f.outsideFirstParagraph = .negated ∨ f.counterfeit = .negated ∨
      f.made = .negated ∧ f.sold = .negated ∧ f.issued = .negated) := by
  simp only [counterfeitSupply, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] def supplierConsequences :
    LegalModel (Supply → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := supplyText, methods := [.literal]
     conclusion := "构成违反治安管理行为的由公安机关依法给予治安管理处罚，构成犯罪的依法追究刑事责任。"
     scopeNote := "依次输出两条路径各自的条件。行为成立不推定构成，结果不决定责任竞合、移送或并处。"
     assumptions := ["外部法律评价须对应本次假证行为，不得借用他案结论。"]
     externalFacts := ["是否构成违反治安管理行为、是否构成犯罪。"] },
    fun f security crime =>
      ((counterfeitSupply.expected f).and security, (counterfeitSupply.expected f).and crime)⟩

theorem supplier_consequences_iff (f : Supply) (s c : FactStatus) :
    ((supplierConsequences.expected f s c).1 = .established ↔
      counterfeitSupply.expected f = .established ∧ s = .established) ∧
    ((supplierConsequences.expected f s c).2 = .established ↔
      counterfeitSupply.expected f = .established ∧ c = .established) ∧
    ((supplierConsequences.expected f s c).1 = .negated ↔
      counterfeitSupply.expected f = .negated ∨ s = .negated) ∧
    ((supplierConsequences.expected f s c).2 = .negated ↔
      counterfeitSupply.expected f = .negated ∨ c = .negated) :=
  ⟨FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_established_iff _ _,
   FactStatus.and_eq_negated_iff _ _, FactStatus.and_eq_negated_iff _ _⟩

/-! ## 第三款 不当取得证书与购买、使用假证 -/

@[legal_model] structure Acquisition where
  obtained : FactStatus
  throughFraud : FactStatus
  throughOtherImproperMeans : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def revokeCertificate : LegalModel (Acquisition → FactStatus) :=
  ⟨{ source := holderText, methods := [.literal]
     conclusion := "以欺诈行为或其他不正当手段获得证书，由颁发机构撤销相关证书。"
     scopeNote := "作弊、剽窃、抄袭是欺诈的例示。未获证或仅有与获证无关的行为不能据此撤证。"
     assumptions := ["核查获证人与颁发机构之间的同一证书，不判断是否撤销学位。"]
     externalFacts := ["是否获证，欺诈或其他不正当手段与取得该证的因果联系。"] },
    fun f => f.obtained.and (f.throughFraud.or f.throughOtherImproperMeans)⟩

theorem revocation_iff (f : Acquisition) :
    (revokeCertificate.expected f = .established ↔ f.obtained = .established ∧
      (f.throughFraud = .established ∨ f.throughOtherImproperMeans = .established)) ∧
    (revokeCertificate.expected f = .negated ↔ f.obtained = .negated ∨
      f.throughFraud = .negated ∧ f.throughOtherImproperMeans = .negated) := by
  simp only [revokeCertificate, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] structure UseOfCertificate where
  counterfeit : FactStatus
  bought : FactStatus
  used : FactStatus
  publicSecurityOffence : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def buyerOrUserPenalty : LegalModel (UseOfCertificate → FactStatus) :=
  ⟨{ source := holderText, methods := [.literal]
     conclusion := "购买或者使用假证，构成违反治安管理行为的，由公安机关依法给予治安管理处罚。"
     scopeNote := "此句不要求制造或销售，不将单纯持有作为使用，不判断其他法律责任。"
     assumptions := ["治安构成对应同一人的本次购买或使用。"]
     externalFacts := ["假冒性质、购买、使用和治安构成。"] },
    fun f => f.counterfeit.and ((f.bought.or f.used).and f.publicSecurityOffence)⟩

theorem buyer_or_user_iff (f : UseOfCertificate) :
    (buyerOrUserPenalty.expected f = .established ↔ f.counterfeit = .established ∧
      (f.bought = .established ∨ f.used = .established) ∧ f.publicSecurityOffence = .established) ∧
    (buyerOrUserPenalty.expected f = .negated ↔ f.counterfeit = .negated ∨
      f.bought = .negated ∧ f.used = .negated ∨ f.publicSecurityOffence = .negated) := by
  simp only [buyerOrUserPenalty, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

/-- 已查明靠欺诈获证，仍可分别保留颁证行为是否违法、假证买用路径的不同结论。 -/
theorem fraud_does_not_settle_issuance (lawBreach other bought used security : FactStatus) :
    revokeCertificate.expected ⟨.established, .established, other⟩ = .established ∧
    invalidityDeclaration.expected ⟨.established, .established, lawBreach⟩ = lawBreach ∧
    buyerOrUserPenalty.expected ⟨.negated, bought, used, security⟩ = .negated := by
  cases lawBreach <;> exact ⟨rfl, rfl, rfl⟩

example :
    supplierConsequences.expected
      ⟨.undetermined, .established, .negated, .established, .negated⟩ .established .negated =
      (.undetermined, .negated) := by decide

example :
    buyerOrUserPenalty.expected ⟨.established, .negated, .established, .undetermined⟩ =
      .undetermined := by decide

/-- 所有处理判断逐一绑定相应款次，特别区分第二款和第三款的治安处罚。 -/
theorem certificate_sources :
    let addr (p : String) : LawSource.Provision :=
      ⟨.registered "cn_04_024", "2021-04-30", 82, p⟩
    [invalidityDeclaration.reading.source.provision, dispositionGap.reading.source.provision,
     additionalMeasures.reading.source.provision, discipline.reading.source.provision,
     suspensionWithinBounds.reading.source.provision,
     counterfeitSupply.reading.source.provision, supplierConsequences.reading.source.provision,
     revokeCertificate.reading.source.provision, buyerOrUserPenalty.reading.source.provision] =
    [addr "1", addr "1", addr "1", addr "1", addr "1",
     addr "2", addr "2", addr "3", addr "3"] := by rfl

end CnLaw.Semantics.Administrative.Education.CertificateConsequences
