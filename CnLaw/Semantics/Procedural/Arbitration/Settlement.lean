import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 仲裁和解撤回、调解书签收与反悔后的程序分流
《中华人民共和国仲裁法》（2025-09-12 修订，2026-03-01 施行）第62–65条。
https://legalinfo.moj.gov.cn/pub/sfbzhfx/zt/2025nzt0120/xcgvxxddzcf/202509/t20250915_525094.html

限普通境内机构仲裁中的同一争议。分别核验当事人和解与仲裁庭调解。
撤回后反悔、调解不成、有效签收前反悔发生在不同阶段，均不等同于撤销裁决。
-/

namespace CnLaw.Semantics.Arbitration.Settlement
open CnLaw CnLaw.Organization

@[legal_source] def art62p1 : LawSource.SourceText :=
  .inEdition ⟨"cn_09_004", "2025-09-12"⟩ 62 "1"
    "当事人申请仲裁后，可以自行和解。达成和解协议的，可以请求仲裁庭根据和解协议作出裁决书，也可以撤回仲裁申请。"

@[legal_source] def art63p1 : LawSource.SourceText :=
  .inEdition ⟨"cn_09_004", "2025-09-12"⟩ 63 "1"
    "当事人达成和解协议，撤回仲裁申请后反悔的，可以根据仲裁协议申请仲裁。"

@[legal_source] def art64p1 : LawSource.SourceText :=
  .inEdition ⟨"cn_09_004", "2025-09-12"⟩ 64 "1"
    "仲裁庭在作出裁决前，可以先行调解。当事人自愿调解的，仲裁庭应当调解。调解不成的，应当及时作出裁决。"

@[legal_source] def art64p2 : LawSource.SourceText :=
  .inEdition ⟨"cn_09_004", "2025-09-12"⟩ 64 "2"
    "调解达成协议的，仲裁庭应当制作调解书或者根据协议的结果制作裁决书。调解书与裁决书具有同等法律效力。"

@[legal_source] def art65p1 : LawSource.SourceText :=
  .inEdition ⟨"cn_09_004", "2025-09-12"⟩ 65 "1"
    "调解书应当写明仲裁请求和当事人协议的结果。调解书由仲裁员签名，加盖仲裁机构印章，送达双方当事人。"

@[legal_source] def art65p2 : LawSource.SourceText :=
  .inEdition ⟨"cn_09_004", "2025-09-12"⟩ 65 "2"
    "调解书经双方当事人签收后，即发生法律效力。"

@[legal_source] def art65p3 : LawSource.SourceText :=
  .inEdition ⟨"cn_09_004", "2025-09-12"⟩ 65 "3"
    "在调解书签收前当事人反悔的，仲裁庭应当及时作出裁决。"

/-- 依次为自行和解、依协议申请制作裁决书、撤回申请。后两项不推定同时行使。 -/
@[legal_model] def settlement : LegalModel
    (FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art62p1
     methods := [.literal]
     conclusion := "申请仲裁后可自行和解。达成和解协议后可请求按协议裁决，亦可撤回申请。"
     scopeNote := "仅判本条依据，第二句在第一句的申请后阶段适用。"
     externalFacts := ["已申请仲裁、已就同一争议达成有效和解协议。"] },
   fun applied agreed => (applied, applied.and agreed, applied.and agreed)⟩

theorem settlement_exact (a h : FactStatus) :
    settlement.expected a h =
      (a, if a = .negated ∨ h = .negated then (.negated, .negated)
          else if a = .established ∧ h = .established then (.established, .established)
          else (.undetermined, .undetermined)) := by
  cases a <;> cases h <;> decide

@[legal_model] def renewal : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art63p1
     methods := [.literal, .systematic]
     conclusion := "和解、撤回后反悔者可依仲裁协议再申请。"
     scopeNote := "和解协议与可据以申请的仲裁协议分别核定，不推定原程序自动恢复。"
     externalFacts := ["和解成立、随后撤回本次申请、在撤回后反悔、存在可援用的仲裁协议。"] },
   fun settled withdrew changed basis => ((settled.and withdrew).and changed).and basis⟩

theorem renewal_iff (s w c b : FactStatus) :
    (renewal.expected s w c b = .established ↔
      ((s = .established ∧ w = .established) ∧ c = .established) ∧ b = .established) ∧
    (renewal.expected s w c b = .negated ↔
      ((s = .negated ∨ w = .negated) ∨ c = .negated) ∨ b = .negated) := by
  simp [renewal, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem renewal_pending :
    renewal.expected .established .established .established .undetermined = .undetermined ∧
    renewal.expected .established .negated .established .established = .negated := by decide

/-- 先行调解许可与应调解义务不同，第三项只判断因调解不成及时裁决。 -/
@[legal_model] def mediationDuties : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art64p1
     methods := [.literal]
     conclusion := "裁决前可调解，自愿调解时应调解，调解不成应及时裁决。"
     scopeNote := "在各阶段分别判断，应调解不意味着已经实际调解。"
     externalFacts := ["处于裁决前、当事人自愿调解、已实际调解且不成。"] },
   fun before voluntary failed => (before, before.and voluntary, before.and failed)⟩

theorem mediation_iff (b v f : FactStatus) :
    (mediationDuties.expected b v f).1 = b ∧
    ((mediationDuties.expected b v f).2.1 = .established ↔ b = .established ∧ v = .established) ∧
    ((mediationDuties.expected b v f).2.1 = .negated ↔ b = .negated ∨ v = .negated) ∧
    ((mediationDuties.expected b v f).2.2 = .established ↔ b = .established ∧ f = .established) ∧
    ((mediationDuties.expected b v f).2.2 = .negated ↔ b = .negated ∨ f = .negated) := by
  simp [mediationDuties, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

@[legal_model] def missingInstrument : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art64p2
     methods := [.literal]
     conclusion := "调解达成协议时应制作调解书或根据协议结果制作裁决书，两者具有同等法律效力。"
     scopeNote := "仅判断两种文书均缺失，不判生效时点相同。限制作义务已到核查时点且无反悔。"
     externalFacts := ["调解达成协议、已制作调解书、已依协议结果制作裁决书。"] },
   fun agreed statement award => agreed.and (statement.or award).not⟩

theorem mediation_outcome (a s w : FactStatus) :
    (missingInstrument.expected a s w = .established ↔
      a = .established ∧ s = .negated ∧ w = .negated) ∧
    (missingInstrument.expected a s w = .negated ↔
      a = .negated ∨ s = .established ∨ w = .established) := by
  cases a <;> cases s <;> cases w <;> decide

/-- 内容要求与签名、印章、送达分开。送达与实际签收另核。 -/
@[legal_model] def formalities : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art65p1
     methods := [.literal]
     conclusion := "调解书应载请求和协议结果，须签名、盖章、送达双方。"
     scopeNote := "核对两组形式要求，不由形式缺失径推无效。"
     externalFacts := ["载明仲裁请求、协议结果，仲裁员签名、机构印章、已送达双方。"] },
   fun claim result signed stamped delivered =>
     (claim.and result, (signed.and stamped).and delivered)⟩

theorem formalities_iff (c r s t d : FactStatus) :
    ((formalities.expected c r s t d).1 = .established ↔ c = .established ∧ r = .established) ∧
    ((formalities.expected c r s t d).1 = .negated ↔ c = .negated ∨ r = .negated) ∧
    ((formalities.expected c r s t d).2 = .established ↔
      (s = .established ∧ t = .established) ∧ d = .established) ∧
    ((formalities.expected c r s t d).2 = .negated ↔
      (s = .negated ∨ t = .negated) ∨ d = .negated) := by
  simp [formalities, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

@[legal_model] def effectiveness : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art65p2
     methods := [.literal]
     conclusion := "双方当事人均签收后调解书即发生法律效力。"
     scopeNote := "限调解书已依法制作且签收前无人反悔。普通双方各一人，不将送达等同于签收。"
     externalFacts := ["一方和另一方已分别有效签收该调解书。"] },
   fun first second => first.and second⟩

theorem receipt_iff (a b : FactStatus) :
    (effectiveness.expected a b = .established ↔ a = .established ∧ b = .established) ∧
    (effectiveness.expected a b = .negated ↔ a = .negated ∨ b = .negated) := by
  cases a <;> cases b <;> decide

theorem one_signature :
    effectiveness.expected .established .negated = .negated ∧
    effectiveness.expected .established .undetermined = .undetermined := by decide

@[legal_model] def awardAfterChange : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art65p3
     methods := [.literal, .systematic]
     conclusion := "在调解书签收前当事人反悔的，仲裁庭应当及时作出裁决。"
     scopeNote := "只判断本款及时裁决义务。签收时点及反悔先后由外部核定，时间不明保留待核。"
     externalFacts := ["当事人反悔、该反悔发生在本款所称签收之前。"] },
   fun changed prior => changed.and prior⟩

theorem prior_repudiation (c p : FactStatus) :
    (awardAfterChange.expected c p = .established ↔ c = .established ∧ p = .established) ∧
    (awardAfterChange.expected c p = .negated ↔ c = .negated ∨ p = .negated) := by
  cases c <;> cases p <;> decide

theorem distinct_routes :
    renewal.expected .established .established .established .established = .established ∧
    awardAfterChange.expected .established .undetermined = .undetermined ∧
    awardAfterChange.expected .established .established = .established := by decide

/-! ## 逐款核验

下列枚举区分同款中的规范分量。逐字匹配抽取记录后，再用对应原文解码。
这些投影核对文本覆盖，具体事实如何改变结论由上面的函数和定理约束。 -/

@[legal_model, legal_non_action] inductive Clause where
  | negotiation
  | settlementChoices
  | renewedApplication
  | mediation
  | voluntary
  | promptAward
  | instrument
  | equivalent
  | contents
  | service
  | activation
  | repudiation
  deriving DecidableEq, Repr

@[legal_model] def negotiationText : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ 62 "1"
    "当事人申请仲裁后，可以自行和解。").literalModel "当事人申请仲裁后，可以自行和解"
    "仅核第62条第1款中本分量的文本对应。" [.negotiation]

@[legal_model] def negotiationMap : LegalModel.EnumerationMapping negotiationText :=
  negotiationText.mapSingleExplicit "当事人申请仲裁后，可以自行和解" [.negotiation]

@[norm_projection] def negotiationProjection : LegalModel.EnumerationProjection negotiationText :=
  negotiationMap.statement .permission "当事人"
    (decode := negotiationMap.decodeExact
      "自行和解"
      "当事人申请仲裁后，可以自行和解")
    (prerequisites := ["申请仲裁后"])

/-- 第62条第1款后句投影模型：引文与上游记录全句一致以便逐字对照，但映射词项仅覆盖上游已抽取的请求裁决区间。 -/
@[legal_model] def settlementChoicesText : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ 62 "1"
    "达成和解协议的，可以请求仲裁庭根据和解协议作出裁决书，也可以撤回仲裁申请。").literalModel
    "第62条第1款后句的请求裁决权限（投影映射限定于已抽取区间）。"
    "上游引文为全句而事项栏遗漏撤回申请；投影只映射「达成和解协议的，可以请求仲裁庭根据和解协议作出裁决书」区间，撤回分句另作无投影字符映射。" [.settlementChoices]

@[legal_model] def settlementChoicesMap : LegalModel.EnumerationMapping settlementChoicesText :=
  settlementChoicesText.mapSingleExplicit
    "达成和解协议的，可以请求仲裁庭根据和解协议作出裁决书" [.settlementChoices]

@[norm_projection] def settlementChoicesProjection : LegalModel.EnumerationProjection settlementChoicesText :=
  settlementChoicesMap.statement .permission "当事人"
    (decode := settlementChoicesMap.decodeExact
      "请求仲裁庭根据和解协议作出裁决书"
      "达成和解协议的，可以请求仲裁庭根据和解协议作出裁决书")
    (prerequisites := ["达成和解协议"])

@[legal_model, legal_non_action] inductive SettlementWithdrawalGapClause where
  | withdrawApplication
  deriving DecidableEq, Repr

@[legal_model] def settlementWithdrawalGapScope : LegalModel (List SettlementWithdrawalGapClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ 62 "1"
    "也可以撤回仲裁申请").literalModel
    "撤回仲裁申请选择权对应原文分句。"
    "上游结构化事项字段遗漏该分句，仅补原文字符映射而不附投影，使第62条诚实保留部分覆盖与抽取漏项复核提示。"
    [.withdrawApplication]

@[legal_model] def settlementWithdrawalGapMapping :
    LegalModel.EnumerationMapping settlementWithdrawalGapScope :=
  settlementWithdrawalGapScope.mapSingle "也可以撤回仲裁申请"

theorem settlementChoicesMap_decode_pinned :
    settlementChoicesMap.decode "达成和解协议的，可以请求仲裁庭根据和解协议作出裁决书" =
      some [.settlementChoices] ∧
    settlementChoicesMap.decode "也可以撤回仲裁申请" = none := by
  decide

theorem settlementWithdrawalGapMapping_decode_pinned :
    settlementWithdrawalGapMapping.decode "也可以撤回仲裁申请" = some [.withdrawApplication] ∧
    settlementWithdrawalGapMapping.decode "请求仲裁庭根据和解协议作出裁决书" = none := by
  decide

@[legal_model] def renewedApplicationText : LegalModel (List Clause) :=
  art63p1.literalModel "当事人达成和解协议，撤回仲裁申请后反悔的，可以根据仲裁协议申请仲裁"
    "仅核第63条第1款中本分量的文本对应。" [.renewedApplication]

@[legal_model] def renewedApplicationMap : LegalModel.EnumerationMapping renewedApplicationText :=
  renewedApplicationText.mapSingleExplicit "当事人达成和解协议，撤回仲裁申请后反悔的，可以根据仲裁协议申请仲裁" [.renewedApplication]

@[norm_projection] def renewedApplicationProjection : LegalModel.EnumerationProjection renewedApplicationText :=
  renewedApplicationMap.statement .permission "当事人"
    (decode := renewedApplicationMap.decodeExact
      "根据仲裁协议申请仲裁"
      "当事人达成和解协议，撤回仲裁申请后反悔的，可以根据仲裁协议申请仲裁")
    (prerequisites := ["达成和解协议，撤回仲裁申请后反悔"])

@[legal_model] def mediationText : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ 64 "1"
    "仲裁庭在作出裁决前，可以先行调解。").literalModel "仲裁庭在作出裁决前，可以先行调解"
    "仅核第64条第1款中本分量的文本对应。" [.mediation]

@[legal_model] def mediationMap : LegalModel.EnumerationMapping mediationText :=
  mediationText.mapSingleExplicit "仲裁庭在作出裁决前，可以先行调解" [.mediation]

@[norm_projection] def mediationProjection : LegalModel.EnumerationProjection mediationText :=
  mediationMap.statement .permission "仲裁庭"
    (decode := mediationMap.decodeExact
      "先行调解"
      "仲裁庭在作出裁决前，可以先行调解")
    (prerequisites := ["在作出裁决前"])

@[legal_model] def voluntaryText : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ 64 "1"
    "当事人自愿调解的，仲裁庭应当调解。").literalModel "当事人自愿调解的，仲裁庭应当调解"
    "仅核第64条第1款中本分量的文本对应。" [.voluntary]

@[legal_model] def voluntaryMap : LegalModel.EnumerationMapping voluntaryText :=
  voluntaryText.mapSingleExplicit "当事人自愿调解的，仲裁庭应当调解" [.voluntary]

@[norm_projection] def voluntaryProjection : LegalModel.EnumerationProjection voluntaryText :=
  voluntaryMap.statement .duty "仲裁庭"
    (decode := voluntaryMap.decodeExact
      "调解"
      "当事人自愿调解的，仲裁庭应当调解")
    (prerequisites := ["当事人自愿调解"])

@[legal_model] def promptAwardText : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ 64 "1"
    "调解不成的，应当及时作出裁决。").literalModel "调解不成的，应当及时作出裁决"
    "仅核第64条第1款中本分量的文本对应。" [.promptAward]

@[legal_model] def promptAwardMap : LegalModel.EnumerationMapping promptAwardText :=
  promptAwardText.mapSingleExplicit "调解不成的，应当及时作出裁决" [.promptAward]

@[norm_projection] def promptAwardProjection : LegalModel.EnumerationProjection promptAwardText :=
  promptAwardMap.statement .duty "仲裁庭"
    (decode := promptAwardMap.decodeExact
      "及时作出裁决"
      "调解不成的，应当及时作出裁决")
    (prerequisites := ["调解不成"])

@[legal_model] def instrumentText : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ 64 "2"
    "调解达成协议的，仲裁庭应当制作调解书或者根据协议的结果制作裁决书。").literalModel "调解达成协议的，仲裁庭应当制作调解书或者根据协议的结果制作裁决书"
    "仅核第64条第2款中本分量的文本对应。" [.instrument]

@[legal_model] def instrumentMap : LegalModel.EnumerationMapping instrumentText :=
  instrumentText.mapSingleExplicit "调解达成协议的，仲裁庭应当制作调解书或者根据协议的结果制作裁决书" [.instrument]

@[norm_projection] def instrumentProjection : LegalModel.EnumerationProjection instrumentText :=
  instrumentMap.statement .duty "仲裁庭"
    (decode := instrumentMap.decodeExact
      "制作调解书或者根据协议的结果制作裁决书"
      "调解达成协议的，仲裁庭应当制作调解书或者根据协议的结果制作裁决书")
    (prerequisites := ["调解达成协议"])

@[legal_model] def equivalentText : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ 64 "2"
    "调解书与裁决书具有同等法律效力。").literalModel "调解书与裁决书具有同等法律效力"
    "仅核第64条第2款中本分量的文本对应。" [.equivalent]

@[legal_model] def equivalentMap : LegalModel.EnumerationMapping equivalentText :=
  equivalentText.mapSingleExplicit "调解书与裁决书具有同等法律效力" [.equivalent]

@[norm_projection] def equivalentProjection : LegalModel.EnumerationProjection equivalentText :=
  equivalentMap.statement .effect "调解书与裁决书"
    (decode := equivalentMap.decodeExact
      "具有同等法律效力"
      "调解书与裁决书具有同等法律效力")

@[legal_model] def contentsText : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ 65 "1"
    "调解书应当写明仲裁请求和当事人协议的结果。").literalModel "调解书应当写明仲裁请求和当事人协议的结果"
    "仅核第65条第1款中本分量的文本对应。" [.contents]

@[legal_model] def contentsMap : LegalModel.EnumerationMapping contentsText :=
  contentsText.mapSingleExplicit "调解书应当写明仲裁请求和当事人协议的结果" [.contents]

@[norm_projection] def contentsProjection : LegalModel.EnumerationProjection contentsText :=
  contentsMap.statement .duty "调解书"
    (decode := contentsMap.decodeExact
      "写明仲裁请求和当事人协议的结果"
      "调解书应当写明仲裁请求和当事人协议的结果")

@[legal_model] def serviceText : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ 65 "1"
    "调解书由仲裁员签名，加盖仲裁机构印章，送达双方当事人。").literalModel "调解书由仲裁员签名，加盖仲裁机构印章，送达双方当事人"
    "仅核第65条第1款中本分量的文本对应。" [.service]

@[legal_model] def serviceMap : LegalModel.EnumerationMapping serviceText :=
  serviceText.mapSingleExplicit "调解书由仲裁员签名，加盖仲裁机构印章，送达双方当事人" [.service]

@[norm_projection] def serviceProjection : LegalModel.EnumerationProjection serviceText :=
  serviceMap.statement .procedure "仲裁员、仲裁机构"
    (decode := serviceMap.decodeExact
      "调解书由仲裁员签名，加盖仲裁机构印章，送达双方当事人"
      "调解书由仲裁员签名，加盖仲裁机构印章，送达双方当事人")

@[legal_model] def activationText : LegalModel (List Clause) :=
  art65p2.literalModel "调解书经双方当事人签收后，即发生法律效力"
    "仅核第65条第2款中本分量的文本对应。" [.activation]

@[legal_model] def activationMap : LegalModel.EnumerationMapping activationText :=
  activationText.mapSingleExplicit "调解书经双方当事人签收后，即发生法律效力" [.activation]

@[norm_projection] def activationProjection : LegalModel.EnumerationProjection activationText :=
  activationMap.statement .effect "调解书"
    (decode := activationMap.decodeExact
      "发生法律效力"
      "调解书经双方当事人签收后，即发生法律效力")
    (prerequisites := ["经双方当事人签收"])
    (proceduralTiming := some "签收后")

@[legal_model] def repudiationText : LegalModel (List Clause) :=
  art65p3.literalModel "在调解书签收前当事人反悔的，仲裁庭应当及时作出裁决"
    "仅核第65条第3款中本分量的文本对应。" [.repudiation]

@[legal_model] def repudiationMap : LegalModel.EnumerationMapping repudiationText :=
  repudiationText.mapSingleExplicit "在调解书签收前当事人反悔的，仲裁庭应当及时作出裁决" [.repudiation]

@[norm_projection] def repudiationProjection : LegalModel.EnumerationProjection repudiationText :=
  repudiationMap.statement .duty "仲裁庭"
    (decode := repudiationMap.decodeExact
      "及时作出裁决"
      "在调解书签收前当事人反悔的，仲裁庭应当及时作出裁决")
    (prerequisites := ["在调解书签收前当事人反悔"])

end CnLaw.Semantics.Arbitration.Settlement
