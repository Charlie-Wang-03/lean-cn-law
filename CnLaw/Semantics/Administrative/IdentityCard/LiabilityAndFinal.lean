import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Administrative.IdentityCard.Procedures
import CnLaw.Semantics.Shared.FixedFine

/-!
# 《中华人民共和国居民身份证法》法律责任与附则（第16至18、20至23条）

中华人民共和国居民身份证法，版别 2011-10-29（2011年10月29日修正，2012-01-01 起施行）。
本模块覆盖违反证件管理秩序的行政处罚与收缴（第16至17条）、伪造变造及涉罪刑事责任（第18条）、
人民警察履职违法责任（第20条）、证件工本费与减免及上缴国库（第21条）、现役军人及武警另行规定（第22条）
以及施行日期、旧条例废止与新旧证件过渡效力（第23条）。第19条信息泄露责任位于 `IdentityCard.Procedures`。
-/

namespace CnLaw.Semantics.Administrative.IdentityCard.LiabilityAndFinal
open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.FixedFine
open CnLaw.Semantics.IdentityCard.Procedures

/-! ## 第16条：骗领、出租出借转让与非法扣押的行政处罚 -/

/-- 第16条明列的三类违法行为。 -/
@[legal_model, legal_non_action] inductive Art16Act where
  | falseMaterialsFraud
  | rentLendTransfer
  | unlawfulSeizure
  deriving DecidableEq, Repr

@[legal_model] def art16Acts : LegalModel (List Art16Act) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 16) "1"
         "有下列行为之一的，由公安机关给予警告，并处二百元以下罚款，有违法所得的，没收违法所得："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 16) "1.1"
         "（一）使用虚假证明材料骗领居民身份证的；", .relatedProvision, "第一项。"⟩,
       ⟨.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 16) "1.2"
         "（二）出租、出借、转让居民身份证的；", .relatedProvision, "第二项。"⟩,
       ⟨.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 16) "1.3"
         "（三）非法扣押他人居民身份证的。", .relatedProvision, "第三项。"⟩]
     conclusion := "三类行为任一成立即触发警告并处二百元以下罚款；有违法所得的没收违法所得。"
     scopeNote := "仅列第十六条三项违法行为；涉犯罪活动转致第十八条第二款。" },
   [.falseMaterialsFraud, .rentLendTransfer, .unlawfulSeizure]⟩

@[legal_model] def art16ActsMapping : LegalModel.EnumerationMapping art16Acts :=
  art16Acts.mapAtoms [
    ("（一）使用虚假证明材料骗领居民身份证的；", .falseMaterialsFraud),
    ("（二）出租、出借、转让居民身份证的；", .rentLendTransfer),
    ("（三）非法扣押他人居民身份证的。", .unlawfulSeizure)]

/-- 第16条处罚模型：三分量依次为警告并处罚款触发状态、拟处罚款是否符合二百元以下上限（整数分）、是否触发没收违法所得。 -/
@[legal_model] def art16Sanction :
    LegalModel ((Art16Act → FactStatus) → FactStatus → Nat →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art16Acts.reading.source
     methods := [.literal]
     supporting := art16Acts.reading.supporting
     conclusion := "存在三类行为之一时，由公安机关给予警告并处二百元以下罚款（1分至20000分），有违法所得的没收违法所得。"
     scopeNote := "罚款以整数分计量，二百元以下含本数且非零；无拘留罚则。"
     externalFacts := ["三项行为查明状态、是否存在违法所得、拟处罚款金额（分）。"] },
   fun act hasIllegalGain fineFen =>
     let triggered := art16Acts.expected.foldr (fun a rest => (act a).or rest) .negated
     let fineOk := triggered.and (.ofBool (accepts (.band false 0 200) fineFen))
     let confiscate := triggered.and hasIllegalGain
     (triggered, fineOk, confiscate)⟩

theorem art16_sanction_iff (act : Art16Act → FactStatus) (g : FactStatus) (f : Nat) :
    ((art16Sanction.expected act g f).1 = .established ↔
      act .falseMaterialsFraud = .established ∨
      act .rentLendTransfer = .established ∨
      act .unlawfulSeizure = .established) ∧
    ((art16Sanction.expected act g f).2.1 = .established ↔
      (act .falseMaterialsFraud = .established ∨
       act .rentLendTransfer = .established ∨
       act .unlawfulSeizure = .established) ∧ 1 ≤ f ∧ f ≤ 20000) ∧
    ((art16Sanction.expected act g f).2.2 = .established ↔
      (act .falseMaterialsFraud = .established ∨
       act .rentLendTransfer = .established ∨
       act .unlawfulSeizure = .established) ∧ g = .established) := by
  have hf : accepts (.band false 0 200) f = true ↔ 1 ≤ f ∧ f ≤ 20000 := by
    simp [accepts_band]
  simp only [art16Sanction, art16Acts, List.foldr, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.ofBool_eq_established_iff,
    FactStatus.or_negated, hf]
  grind

/-! ## 第17条：冒用、使用骗领或买卖使用伪造变造证件的处罚与收缴 -/

/-- 第17条第1款明列的两类严重违法行为。 -/
@[legal_model, legal_non_action] inductive Art17Act where
  | impersonateOrUseFraudCard
  | tradeOrUseForgedAlteredCard
  deriving DecidableEq, Repr

@[legal_model] def art17Acts : LegalModel (List Art17Act) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 17) "1"
         "有下列行为之一的，由公安机关处二百元以上一千元以下罚款，或者处十日以下拘留，有违法所得的，没收违法所得："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 17) "1.1"
         "（一）冒用他人居民身份证或者使用骗领的居民身份证的；", .relatedProvision, "第一项。"⟩,
       ⟨.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 17) "1.2"
         "（二）购买、出售、使用伪造、变造的居民身份证的。", .relatedProvision, "第二项。"⟩]
     conclusion := "两项行为任一成立即由公安机关择一处二百至一千元罚款或十日以下拘留，并没收违法所得。"
     scopeNote := "伪造、变造本身直入第十八条第一款刑责；涉犯罪活动见第十八条第二款。" },
   [.impersonateOrUseFraudCard, .tradeOrUseForgedAlteredCard]⟩

@[legal_model] def art17ActsMapping : LegalModel.EnumerationMapping art17Acts :=
  art17Acts.mapAtoms [
    ("（一）冒用他人居民身份证或者使用骗领的居民身份证的；", .impersonateOrUseFraudCard),
    ("（二）购买、出售、使用伪造、变造的居民身份证的。", .tradeOrUseForgedAlteredCard)]

/-- 第17条第1款处罚模型：四分量依次为处罚触发状态、拟处罚款是否落入200至1000元区间（整数分）、
拟处拘留是否落入1至10日区间、是否触发没收违法所得。 -/
@[legal_model] def art17Sanction :
    LegalModel ((Art17Act → FactStatus) → FactStatus → Nat → Nat →
      FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art17Acts.reading.source
     methods := [.literal]
     supporting := art17Acts.reading.supporting
     conclusion := "罚款二百元以上一千元以下与十日以下拘留为择一罚则，端点均含本数，有违法所得则没收。"
     scopeNote := "罚款以整数分计量（20000至100000分），拘留按整日计（1至10日）。"
     externalFacts := ["两项行为查明状态、是否存在违法所得、拟处罚款金额（分）与拟处拘留日数。"] },
   fun act hasIllegalGain fineFen detentionDays =>
     let triggered := art17Acts.expected.foldr (fun a rest => (act a).or rest) .negated
     let fineOk := triggered.and (.ofBool (accepts (.band false 200 1000) fineFen))
     let detOk := triggered.and (.ofBool (decide (1 ≤ detentionDays ∧ detentionDays ≤ 10)))
     let confiscate := triggered.and hasIllegalGain
     (triggered, fineOk, detOk, confiscate)⟩

theorem art17_sanction_iff (act : Art17Act → FactStatus) (g : FactStatus) (f d : Nat) :
    ((art17Sanction.expected act g f d).1 = .established ↔
      act .impersonateOrUseFraudCard = .established ∨
      act .tradeOrUseForgedAlteredCard = .established) ∧
    ((art17Sanction.expected act g f d).2.1 = .established ↔
      (act .impersonateOrUseFraudCard = .established ∨
       act .tradeOrUseForgedAlteredCard = .established) ∧ 20000 ≤ f ∧ f ≤ 100000) ∧
    ((art17Sanction.expected act g f d).2.2.1 = .established ↔
      (act .impersonateOrUseFraudCard = .established ∨
       act .tradeOrUseForgedAlteredCard = .established) ∧ 1 ≤ d ∧ d ≤ 10) ∧
    ((art17Sanction.expected act g f d).2.2.2 = .established ↔
      (act .impersonateOrUseFraudCard = .established ∨
       act .tradeOrUseForgedAlteredCard = .established) ∧ g = .established) := by
  have hf : accepts (.band false 200 1000) f = true ↔ 20000 ≤ f ∧ f ≤ 100000 := by
    simp [accepts_band]
  simp only [art17Sanction, art17Acts, List.foldr, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.ofBool_eq_established_iff,
    decide_eq_true_eq, FactStatus.or_negated, hf]
  grind

/-- 第16条与第17条的二百元边界交汇定理：恰在二百元（20000分）同时落入两档罚款区间，两侧各差一分即严格分离。 -/
theorem art16_art17_fine_boundary (a16 : Art16Act → FactStatus) (a17 : Art17Act → FactStatus)
    (g : FactStatus) (d : Nat)
    (h16 : (art16Sanction.expected a16 g 20000).1 = .established)
    (h17 : (art17Sanction.expected a17 g 20000 d).1 = .established) :
    ((art16Sanction.expected a16 g 20000).2.1 = .established ∧
     (art17Sanction.expected a17 g 20000 d).2.1 = .established) ∧
    ((art16Sanction.expected a16 g 19999).2.1 = .established ∧
     (art17Sanction.expected a17 g 19999 d).2.1 = .negated) ∧
    ((art16Sanction.expected a16 g 20001).2.1 = .negated ∧
     (art17Sanction.expected a17 g 20001 d).2.1 = .established) := by
  have h16' : a16 .falseMaterialsFraud = .established ∨
      a16 .rentLendTransfer = .established ∨ a16 .unlawfulSeizure = .established :=
    (art16_sanction_iff a16 g 20000).1.mp h16
  have h17' : a17 .impersonateOrUseFraudCard = .established ∨
      a17 .tradeOrUseForgedAlteredCard = .established :=
    (art17_sanction_iff a17 g 20000 d).1.mp h17
  refine ⟨⟨(art16_sanction_iff a16 g 20000).2.1.mpr ⟨h16', by omega, by omega⟩,
           (art17_sanction_iff a17 g 20000 d).2.1.mpr ⟨h17', by omega, by omega⟩⟩, ?_, ?_⟩
  · refine ⟨(art16_sanction_iff a16 g 19999).2.1.mpr ⟨h16', by omega, by omega⟩, ?_⟩
    simp [art17Sanction, accepts, inspect, FactStatus.ofBool, FactStatus.and_negated]
  · refine ⟨?_, (art17_sanction_iff a17 g 20001 d).2.1.mpr ⟨h17', by omega, by omega⟩⟩
    simp [art16Sanction, accepts, inspect, FactStatus.ofBool, FactStatus.and_negated]

/-- 第17条第2款明列应由公安机关予以收缴的三类违法证件。 -/
@[legal_model, legal_non_action] inductive IllicitCardKind where
  | forged
  | altered
  | fraudulentlyObtained
  deriving DecidableEq, Repr

@[legal_model] def illicitCardKinds : LegalModel (List IllicitCardKind) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 17) "2"
         "伪造、变造的居民身份证和骗领的居民身份证，由公安机关予以收缴。"
     methods := [.literal]
     conclusion := "伪造、变造与骗领三类居民身份证均应由公安机关予以收缴。"
     scopeNote := "收缴针对证件本身，不以行政罚款或拘留是否并处为前提。" },
   [.forged, .altered, .fraudulentlyObtained]⟩

@[legal_model] def illicitCardKindsMapping : LegalModel.EnumerationMapping illicitCardKinds :=
  illicitCardKinds.mapAtoms [
    ("伪造", .forged), ("变造", .altered), ("骗领", .fraudulentlyObtained)]

/-- 第17条第2款：伪造、变造或骗领的居民身份证均触发公安机关收缴。 -/
@[legal_model] def art17CardSeizure : LegalModel ((IllicitCardKind → FactStatus) → FactStatus) :=
  ⟨{ source := illicitCardKinds.reading.source
     methods := [.literal]
     conclusion := "证件属于伪造、变造或骗领之一即应由公安机关予以收缴；三类均排除则不适用本款收缴。"
     scopeNote := "仅核证件属性是否触发收缴。"
     externalFacts := ["证件是否系伪造、变造或骗领。"] },
   fun isKind => illicitCardKinds.expected.foldr (fun k rest => (isKind k).or rest) .negated⟩

theorem art17_card_seizure_iff (k : IllicitCardKind → FactStatus) :
    (art17CardSeizure.expected k = .established ↔
      k .forged = .established ∨ k .altered = .established ∨
      k .fraudulentlyObtained = .established) ∧
    (art17CardSeizure.expected k = .negated ↔
      k .forged = .negated ∧ k .altered = .negated ∧ k .fraudulentlyObtained = .negated) := by
  simp only [art17CardSeizure, illicitCardKinds, List.foldr,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, FactStatus.or_negated]
  grind

/-! ## 第18条：伪造变造及涉罪活动刑事责任 -/

/-- 第18条第1款：伪造或变造居民身份证的，依法追究刑事责任。 -/
@[legal_model] def art18ForgeAlterCrime : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 18) "1"
         "伪造、变造居民身份证的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "实施伪造或变造居民身份证行为之一即触发依法追究刑事责任路径。"
     scopeNote := "具体罪名与量刑转致刑法，本函数不替代刑事构成认定。"
     externalFacts := ["是否实施伪造居民身份证、是否实施变造居民身份证。"] },
   fun forged altered => forged.or altered⟩

theorem art18_forge_alter_iff (f a : FactStatus) :
    (art18ForgeAlterCrime.expected f a = .established ↔ f = .established ∨ a = .established) ∧
    (art18ForgeAlterCrime.expected f a = .negated ↔ f = .negated ∧ a = .negated) := by
  cases f <;> cases a <;> decide

/-- 第18条第2款：有第16条、第17条所列行为之一并从事犯罪活动的，依法追究刑事责任。 -/
@[legal_model] def art18CriminalActivity :
    LegalModel ((Art16Act → FactStatus) → (Art17Act → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 18) "2"
         "有本法第十六条、第十七条所列行为之一，从事犯罪活动的，依法追究刑事责任。"
     methods := [.literal, .systematic]
     supporting := [⟨art16Acts.reading.source, .relatedProvision, "转致第十六条三项行为。"⟩,
       ⟨art17Acts.reading.source, .relatedProvision, "转致第十七条两项行为。"⟩]
     conclusion := "须同时满足存在第十六条或第十七条所列行为之一且从事犯罪活动，缺一则不进入本款刑责路径。"
     scopeNote := "未从事犯罪活动时仍按第十六条、第十七条行政处罚处理。"
     externalFacts := ["第十六条与第十七条各行为查明状态、是否从事犯罪活动。"] },
   fun a16 a17 criminalActivity =>
     let any16 := art16Acts.expected.foldr (fun a rest => (a16 a).or rest) .negated
     let any17 := art17Acts.expected.foldr (fun a rest => (a17 a).or rest) .negated
     (any16.or any17).and criminalActivity⟩

theorem art18_criminal_activity_iff (a16 : Art16Act → FactStatus) (a17 : Art17Act → FactStatus)
    (c : FactStatus) :
    (art18CriminalActivity.expected a16 a17 c = .established ↔
      c = .established ∧
      (a16 .falseMaterialsFraud = .established ∨ a16 .rentLendTransfer = .established ∨
       a16 .unlawfulSeizure = .established ∨ a17 .impersonateOrUseFraudCard = .established ∨
       a17 .tradeOrUseForgedAlteredCard = .established)) ∧
    (art18CriminalActivity.expected a16 a17 c = .negated ↔
      c = .negated ∨
      (a16 .falseMaterialsFraud = .negated ∧ a16 .rentLendTransfer = .negated ∧
       a16 .unlawfulSeizure = .negated ∧ a17 .impersonateOrUseFraudCard = .negated ∧
       a17 .tradeOrUseForgedAlteredCard = .negated)) := by
  simp only [art18CriminalActivity, art16Acts, art17Acts, List.foldr,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, FactStatus.or_negated]
  grind

/-! ## 第20条：人民警察五类履职违法行为的处分与刑事责任 -/

/-- 第20条明列的人民警察五类履职违法行为。 -/
@[legal_model, legal_non_action] inductive PoliceMisconduct where
  | briberyOrGain
  | unlawfulIdOrDataEntry
  | unjustifiedDelay
  | unlawfulInspectOrSeizeHarm
  | unlawfulDisclosureHarm
  deriving DecidableEq, Repr

@[legal_model] def policeMisconducts : LegalModel (List PoliceMisconduct) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 20) "1"
         "人民警察有下列行为之一的，根据情节轻重，依法给予行政处分；构成犯罪的，依法追究刑事责任："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 20) "1.1"
         "（一）利用制作、发放、查验居民身份证的便利，收受他人财物或者谋取其他利益的；", .relatedProvision, "第一项。"⟩,
       ⟨.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 20) "1.2"
         "（二）非法变更公民身份号码，或者在居民身份证上登载本法第三条第一款规定项目以外的信息或者故意登载虚假信息的；", .relatedProvision, "第二项。"⟩,
       ⟨.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 20) "1.3"
         "（三）无正当理由不在法定期限内发放居民身份证的；", .relatedProvision, "第三项。"⟩,
       ⟨.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 20) "1.4"
         "（四）违反规定查验、扣押居民身份证，侵害公民合法权益的；", .relatedProvision, "第四项。"⟩,
       ⟨.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 20) "1.5"
         "（五）泄露因制作、发放、查验、扣押居民身份证而知悉的公民个人信息，侵害公民合法权益的。", .relatedProvision, "第五项。"⟩]
     conclusion := "人民警察实施五类行为之一即依法给予行政处分，构成犯罪的依法追究刑事责任。"
     scopeNote := "第三项须无正当理由，第四、五项须同时存在侵害公民合法权益的结果要件。" },
   [.briberyOrGain, .unlawfulIdOrDataEntry, .unjustifiedDelay,
    .unlawfulInspectOrSeizeHarm, .unlawfulDisclosureHarm]⟩

@[legal_model] def policeMisconductsMapping : LegalModel.EnumerationMapping policeMisconducts :=
  policeMisconducts.mapAtoms [
    ("（一）利用制作、发放、查验居民身份证的便利，收受他人财物或者谋取其他利益的；", .briberyOrGain),
    ("（二）非法变更公民身份号码，或者在居民身份证上登载本法第三条第一款规定项目以外的信息或者故意登载虚假信息的；",
      .unlawfulIdOrDataEntry),
    ("（三）无正当理由不在法定期限内发放居民身份证的；", .unjustifiedDelay),
    ("（四）违反规定查验、扣押居民身份证，侵害公民合法权益的；", .unlawfulInspectOrSeizeHarm),
    ("（五）泄露因制作、发放、查验、扣押居民身份证而知悉的公民个人信息，侵害公民合法权益的。",
      .unlawfulDisclosureHarm)]

/-- 第20条各分项的细化事实输入，显式保留第3项「无正当理由」及第4、5项「侵害公民合法权益」要件。 -/
@[legal_model] structure PoliceMisconductFacts where
  isOfficer : FactStatus
  briberyOrGain : FactStatus
  unlawfulIdOrDataEntry : FactStatus
  lateIssuance : FactStatus
  justifiableReason : FactStatus
  unlawfulInspectOrSeize : FactStatus
  unlawfulDisclosure : FactStatus
  infringedCitizenRights : FactStatus
  constitutesCrime : FactStatus

/-- 第20条责任分流：第一分量核依法给予行政处分，第二分量核依法追究刑事责任。主体未确认时两项均待核。 -/
@[legal_model] def policeMisconductLiability :
    LegalModel (PoliceMisconductFacts → FactStatus × FactStatus) :=
  ⟨{ source := policeMisconducts.reading.source
     methods := [.literal]
     supporting := policeMisconducts.reading.supporting
     conclusion := "人民警察身份确认后，五项任一成立即触发行政处分；构成犯罪时并入刑事责任路径。第3项须无正当理由，第4、5项须侵害公民合法权益。"
     scopeNote := "仅判责任路径触发，处分轻重档次与刑法罪名另核。"
     externalFacts := ["人民警察身份、五项行为及正当理由/侵害权益要件、是否构成犯罪。"] },
   fun x =>
     if x.isOfficer = .established then
       let act3 := x.lateIssuance.and x.justifiableReason.not
       let act4 := x.unlawfulInspectOrSeize.and x.infringedCitizenRights
       let act5 := x.unlawfulDisclosure.and x.infringedCitizenRights
       let anyAct := x.briberyOrGain.or (x.unlawfulIdOrDataEntry.or (act3.or (act4.or act5)))
       (anyAct, anyAct.and x.constitutesCrime)
     else (.undetermined, .undetermined)⟩

theorem police_misconduct_liability_iff (x : PoliceMisconductFacts) :
    ((policeMisconductLiability.expected x).1 = .established ↔
      x.isOfficer = .established ∧
      (x.briberyOrGain = .established ∨
       x.unlawfulIdOrDataEntry = .established ∨
       (x.lateIssuance = .established ∧ x.justifiableReason = .negated) ∨
       (x.unlawfulInspectOrSeize = .established ∧ x.infringedCitizenRights = .established) ∨
       (x.unlawfulDisclosure = .established ∧ x.infringedCitizenRights = .established))) ∧
    ((policeMisconductLiability.expected x).2 = .established ↔
      (policeMisconductLiability.expected x).1 = .established ∧ x.constitutesCrime = .established) := by
  by_cases ho : x.isOfficer = .established
  · simp only [policeMisconductLiability, ho, ↓reduceIte, FactStatus.and_eq_established_iff,
      FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff, true_and,
      iff_self, and_self]
  · simp [policeMisconductLiability, ho]

/-- 仅有第3项逾期但存在正当理由，且其余四项均已排除时，不触发第20条处分与刑责。 -/
theorem police_justified_delay_excluded (x : PoliceMisconductFacts)
    (ho : x.isOfficer = .established)
    (h1 : x.briberyOrGain = .negated) (h2 : x.unlawfulIdOrDataEntry = .negated)
    (h3 : x.justifiableReason = .established)
    (h4 : x.unlawfulInspectOrSeize = .negated) (h5 : x.unlawfulDisclosure = .negated) :
    (policeMisconductLiability.expected x).1 = .negated ∧
    (policeMisconductLiability.expected x).2 = .negated := by
  simp [policeMisconductLiability, ho, h1, h2, h3, h4, h5,
    FactStatus.not, FactStatus.and_negated, FactStatus.negated_and, FactStatus.negated_or]

/-! ## 第21条：证件工本费、特困免收与减收范围及上缴国库 -/

/-- 第21条第2款规定的两类免收对象与一类可减收对象。 -/
@[legal_model, legal_non_action] inductive FeeReliefGroup where
  | urbanDibao
  | ruralSpecialHardship
  | otherHardship
  deriving DecidableEq, Repr

@[legal_model] def feeReliefGroups : LegalModel (List FeeReliefGroup) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 21) "2"
         "对城市中领取最低生活保障金的居民、农村中有特殊生活困难的居民，在其初次申请领取和换领居民身份证时，免收工本费。对其他生活确有困难的居民，在其初次申请领取和换领居民身份证时，可以减收工本费。"
     methods := [.literal]
     conclusion := "城市低保居民与农村特殊生活困难居民适用免收，其他生活确有困难居民适用可以减收，均限于初次申领与换领。"
     scopeNote := "仅列第二款法定减免对象，不包含补领情形。" },
   [.urbanDibao, .ruralSpecialHardship, .otherHardship]⟩

@[legal_model] def feeReliefGroupsMapping : LegalModel.EnumerationMapping feeReliefGroups :=
  feeReliefGroups.mapAtoms [
    ("城市中领取最低生活保障金的居民", .urbanDibao),
    ("农村中有特殊生活困难的居民", .ruralSpecialHardship),
    ("其他生活确有困难的居民", .otherHardship)]

/-- 第21条第1至2款工本费规则：三分量依次为应缴纳工本费、应当免收工本费、可以减收工本费。
免收与减收严格限于初次申领与换领，补领一律不适用第二款减免。 -/
@[legal_model] def cardFeeRule :
    LegalModel (FileKind → (FeeReliefGroup → FactStatus) →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 21) "1"
         "公民申请领取、换领、补领居民身份证，应当缴纳证件工本费。"
     methods := [.literal, .systematic]
     supporting := [⟨feeReliefGroups.reading.source, .relatedProvision, "第二款免收与减收情形。"⟩]
     conclusion := "三类申请原则上均应缴纳工本费；仅在初次申请领取或换领时，城市低保与农村特困居民免收，其他生活确有困难居民可以减收。"
     scopeNote := "不计算具体收费标准金额；减免办法由国务院财政部门会同国务院价格主管部门规定。"
     externalFacts := ["申请类别、三类困难居民身份查明状态。"] },
   fun kind inGroup =>
     match kind with
     | .replacement => (.established, .negated, .negated)
     | .initial | .renewal =>
       let exempt := (inGroup .urbanDibao).or (inGroup .ruralSpecialHardship)
       let reduce := exempt.not.and (inGroup .otherHardship)
       (exempt.not, exempt, reduce)⟩

theorem card_fee_rule_iff (k : FileKind) (g : FeeReliefGroup → FactStatus) :
    ((cardFeeRule.expected k g).2.1 = .established ↔
      (k = .initial ∨ k = .renewal) ∧
      (g .urbanDibao = .established ∨ g .ruralSpecialHardship = .established)) ∧
    ((cardFeeRule.expected k g).2.2 = .established ↔
      (k = .initial ∨ k = .renewal) ∧
      g .urbanDibao = .negated ∧ g .ruralSpecialHardship = .negated ∧
      g .otherHardship = .established) ∧
    ((cardFeeRule.expected k g).1 = .established ↔
      k = .replacement ∨ (g .urbanDibao = .negated ∧ g .ruralSpecialHardship = .negated)) := by
  cases k <;> simp only [cardFeeRule, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.or_eq_negated_iff] <;> grind

/-- 补领居民身份证（如丢失补领）一律不落入第21条第2款的免收或减收范围。 -/
theorem replacement_excluded_from_fee_relief (g : FeeReliefGroup → FactStatus) :
    cardFeeRule.expected .replacement g = (.established, .negated, .negated) := rfl

/-- 第21条第3款：公安机关收取的居民身份证工本费全部上缴国库。 -/
@[legal_model] def treasuryRemittance : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 21) "3"
         "公安机关收取的居民身份证工本费，全部上缴国库。"
     methods := [.literal]
     conclusion := "公安机关收取居民身份证工本费时，须全部上缴国库，不得留成或挪作他用。"
     scopeNote := "仅核是否履行全部上缴国库义务。"
     externalFacts := ["是否系公安机关收取的居民身份证工本费、是否已全部上缴国库。"] },
   fun collected remittedInFull =>
     if collected = .established then remittedInFull else .undetermined⟩

theorem treasury_remittance_iff (c r : FactStatus) :
    (treasuryRemittance.expected c r = .established ↔ c = .established ∧ r = .established) ∧
    (treasuryRemittance.expected c r = .negated ↔ c = .established ∧ r = .negated) := by
  cases c <;> cases r <;> decide

/-! ## 第22条：现役军人、人民武装警察另行规定 -/

/-- 第22条明列适用另行规定办法的两类现役群体。 -/
@[legal_model, legal_non_action] inductive ActiveMilitaryGroup where
  | plaActiveDuty
  | papActiveDuty
  deriving DecidableEq, Repr

@[legal_model] def activeMilitaryGroups : LegalModel (List ActiveMilitaryGroup) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 22) "1"
         "现役的人民解放军军人、人民武装警察"
     methods := [.literal]
     conclusion := "现役人民解放军军人与现役人民武装警察适用国务院和中央军事委员会另行规定的具体办法。"
     scopeNote := "不含已退役人员。" },
   [.plaActiveDuty, .papActiveDuty]⟩

@[legal_model] def activeMilitaryGroupsMapping :
    LegalModel.EnumerationMapping activeMilitaryGroups :=
  activeMilitaryGroups.mapAtoms [
    ("现役的人民解放军军人", .plaActiveDuty),
    ("人民武装警察", .papActiveDuty)]

/-- 第22条：第一分量核适用国务院和中央军委另行规定办法，第二分量核适用本法一般平民申领发放程序。 -/
@[legal_model] def militarySpecialRule :
    LegalModel ((ActiveMilitaryGroup → FactStatus) → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 22) "1"
         "现役的人民解放军军人、人民武装警察申请领取和发放居民身份证的具体办法，由国务院和中央军事委员会另行规定。"
     methods := [.literal]
     conclusion := "属于两类现役群体之一适用另行规定办法；两类均排除时适用本法一般程序。"
     scopeNote := "仅区分规范适用通道，不建模国务院和中央军委配套办法具体条文。"
     externalFacts := ["是否系现役人民解放军军人、是否系现役人民武装警察。"] },
   fun isGroup =>
     let special := (isGroup .plaActiveDuty).or (isGroup .papActiveDuty)
     (special, special.not)⟩

theorem military_special_rule_iff (g : ActiveMilitaryGroup → FactStatus) :
    ((militarySpecialRule.expected g).1 = .established ↔
      g .plaActiveDuty = .established ∨ g .papActiveDuty = .established) ∧
    ((militarySpecialRule.expected g).2 = .established ↔
      g .plaActiveDuty = .negated ∧ g .papActiveDuty = .negated) := by
  simp only [militarySpecialRule, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

/-! ## 第23条：施行、旧条例废止与过渡期证件效力 -/

/-- 第23条涉及的三类历史及现行制发来源居民身份证。 -/
@[legal_model, legal_non_action] inductive TransitionalCardOrigin where
  | under1985Regulations
  | underLawBefore2012
  | underLawFrom2012
  deriving DecidableEq, Repr

@[legal_model] def transitionalCardOrigins : LegalModel (List TransitionalCardOrigin) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 23) "2"
         "依照《中华人民共和国居民身份证条例》领取的居民身份证，自2013年1月1日起停止使用。依照本法在2012年1月1日以前领取的居民身份证，在其有效期内，继续有效。"
     methods := [.literal]
     conclusion := "区隔依照旧《居民身份证条例》领取的一代证与依照本法在2012年1月1日前后领取的二代证。"
     scopeNote := "用于过渡期效力判断，不含新换发一代后国务院另定停用日情形。" },
   [.under1985Regulations, .underLawBefore2012, .underLawFrom2012]⟩

@[legal_model] def transitionalCardOriginsMapping :
    LegalModel.EnumerationMapping transitionalCardOrigins :=
  transitionalCardOrigins.mapEntries [
    ("依照《中华人民共和国居民身份证条例》领取的居民身份证", [.under1985Regulations]),
    ("依照本法在2012年1月1日以前领取的居民身份证", [.underLawBefore2012, .underLawFrom2012])]

@[legal_auxiliary "第23条法定施行与过渡截点日期常量（均经 Ymd.valid 核验）"]
def lawEffectiveDate : Ymd := ⟨2004, 1, 1⟩

@[legal_auxiliary "第23条第2款修正施行截点日期常量"]
def amendmentCutoffDate : Ymd := ⟨2012, 1, 1⟩

@[legal_auxiliary "第23条第2款旧条例居民身份证停用日期常量"]
def oldRegulationStopDate : Ymd := ⟨2013, 1, 1⟩

/-- 第23条第2款：按查询日期与是否在证载有效期内判断过渡期证件是否仍可使用。
日期非法时返回未定；旧条例证件自2013年1月1日起一律停止使用；本法2012年1月1日前领取证件在其有效期内继续有效。 -/
@[legal_model] def transitionalCardValidity :
    LegalModel (TransitionalCardOrigin → Ymd → FactStatus → FactStatus) :=
  ⟨{ source := transitionalCardOrigins.reading.source
     methods := [.literal]
     conclusion := "依照旧条例领取的居民身份证自2013年1月1日起停止使用；依照本法在2012年1月1日以前领取的居民身份证在其有效期内不受2013年1月1日截点影响，继续有效。"
     scopeNote := "日期无效时保持未定，不假定国务院已另行决定换发新一代后的停用日。"
     externalFacts := ["证件制发来源、核查公历日期、证件本身是否仍在载明有效期内。"] },
   fun origin queryDate withinCardTerm =>
     if queryDate.valid then
       match origin with
       | .under1985Regulations =>
         if oldRegulationStopDate.toOrdinal ≤ queryDate.toOrdinal then .negated
         else withinCardTerm
       | .underLawBefore2012 | .underLawFrom2012 => withinCardTerm
     else .undetermined⟩

theorem transitional_card_validity_spec (origin : TransitionalCardOrigin) (d : Ymd)
    (w : FactStatus) :
    (d.valid = false → transitionalCardValidity.expected origin d w = .undetermined) ∧
    (d.valid = true → oldRegulationStopDate.toOrdinal ≤ d.toOrdinal →
      transitionalCardValidity.expected .under1985Regulations d w = .negated ∧
      transitionalCardValidity.expected .underLawBefore2012 d w = w) := by
  constructor
  · intro hv
    simp [transitionalCardValidity, hv]
  · intro hv hge
    simp [transitionalCardValidity, hv, hge]

example :
    transitionalCardValidity.expected .under1985Regulations ⟨2012, 12, 31⟩ .established = .established ∧
    transitionalCardValidity.expected .under1985Regulations ⟨2013, 1, 1⟩ .established = .negated ∧
    transitionalCardValidity.expected .underLawBefore2012 ⟨2013, 1, 1⟩ .established = .established ∧
    transitionalCardValidity.expected .under1985Regulations ⟨2013, 2, 29⟩ .established = .undetermined := by
  decide

/-- 第23条第3款：国家决定换发新一代居民身份证后，原居民身份证的停止使用日期由国务院决定。 -/
@[legal_model] def newGenCutoffAuthority : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 23) "3"
         "国家决定换发新一代居民身份证后，原居民身份证的停止使用日期由国务院决定。"
     methods := [.literal]
     conclusion := "国家决定换发新一代居民身份证后，仅国务院有权决定原居民身份证的停止使用日期。"
     scopeNote := "仅核停用日期决定权主体与前提。"
     externalFacts := ["国家是否已决定换发新一代居民身份证、决定主体是否系国务院。"] },
   fun stateDecidedNewGen isStateCouncil => stateDecidedNewGen.and isStateCouncil⟩

theorem new_gen_cutoff_iff (s c : FactStatus) :
    (newGenCutoffAuthority.expected s c = .established ↔ s = .established ∧ c = .established) ∧
    (newGenCutoffAuthority.expected s c = .negated ↔ s = .negated ∨ c = .negated) := by
  cases s <;> cases c <;> decide

/-! ## 逐条原文机器核验投影（第16至18、20至23条） -/

@[legal_model, legal_non_action] inductive FinalNormClause where
  | art16p1Penalty
  | art16p1Item1
  | art16p1Item2
  | art16p1Item3
  | art17p1Penalty
  | art17p1Item1
  | art17p1Item2
  | art17p2Seize
  | art18p1ForgeCrime
  | art18p2ActivityCrime
  | art20p1PolicePenalty
  | art20p1Item1
  | art20p1Item2
  | art20p1Item3
  | art20p1Item4
  | art20p1Item5
  | art21p1CitizenFee
  | art21p1FeeStandard
  | art21p2ExemptVerbatim
  | art21p2ReduceVerbatim
  | art21p2ReliefRules
  | art21p3Treasury
  | art22p1Military
  | art23p1Effective
  | art23p2OldStop
  | art23p2Pre2012Valid
  | art23p3StateCouncilStop
  deriving DecidableEq, Repr

@[legal_model] def nvArt16p1Model : LegalModel (List FinalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 16) "1"
    "有下列行为之一的，由公安机关给予警告，并处二百元以下罚款，有违法所得的，没收违法所得：").literalModel
    "三类违法行为触发警告并处二百元以下罚款及没收违法所得。"
    "定位第16条第1款引导句（三项明细由 art16ActsMapping 覆盖），规则见 art16Sanction。"
    [.art16p1Penalty]

@[legal_model] def nvArt16p1Map : LegalModel.EnumerationMapping nvArt16p1Model :=
  nvArt16p1Model.mapSingleExplicit
    "有下列行为之一的，由公安机关给予警告，并处二百元以下罚款，有违法所得的，没收违法所得："
    [.art16p1Penalty]

@[norm_projection] def nvArt16p1Projection : LegalModel.EnumerationProjection nvArt16p1Model :=
  nvArt16p1Map.statement .penalty "公安机关"
    (decode := nvArt16p1Map.decodeExact
      "给予警告，并处二百元以下罚款，有违法所得的，没收违法所得"
      "有下列行为之一的，由公安机关给予警告，并处二百元以下罚款，有违法所得的，没收违法所得：")
    (prerequisites := ["有下列行为之一：使用虚假证明材料骗领居民身份证、出租出借转让居民身份证、非法扣押他人居民身份证"])
    (quantityConstraint := some "二百元以下罚款")

-- 第16条第1款第（一）至（三）项原文映射（上游 N 抽取未单列各子项引文，确保零实质字符遗漏）
@[legal_model] def nvArt16p1Item1Model : LegalModel (List FinalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 16) "1.1"
    "（一）使用虚假证明材料骗领居民身份证的；").literalModel
    "对应 Art16Act.falseMaterialsFraud。"
    "定位第16条第1款第（一）项原文。" [.art16p1Item1]

@[legal_model] def nvArt16p1Item1Map : LegalModel.EnumerationMapping nvArt16p1Item1Model :=
  nvArt16p1Item1Model.mapSingleExplicit "（一）使用虚假证明材料骗领居民身份证的；" [.art16p1Item1]

@[legal_model] def nvArt16p1Item2Model : LegalModel (List FinalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 16) "1.2"
    "（二）出租、出借、转让居民身份证的；").literalModel
    "对应 Art16Act.rentLendTransfer。"
    "定位第16条第1款第（二）项原文。" [.art16p1Item2]

@[legal_model] def nvArt16p1Item2Map : LegalModel.EnumerationMapping nvArt16p1Item2Model :=
  nvArt16p1Item2Model.mapSingleExplicit "（二）出租、出借、转让居民身份证的；" [.art16p1Item2]

@[legal_model] def nvArt16p1Item3Model : LegalModel (List FinalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 16) "1.3"
    "（三）非法扣押他人居民身份证的。").literalModel
    "对应 Art16Act.unlawfulSeizure。"
    "定位第16条第1款第（三）项原文。" [.art16p1Item3]

@[legal_model] def nvArt16p1Item3Map : LegalModel.EnumerationMapping nvArt16p1Item3Model :=
  nvArt16p1Item3Model.mapSingleExplicit "（三）非法扣押他人居民身份证的。" [.art16p1Item3]

@[legal_model] def nvArt17p1Model : LegalModel (List FinalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 17) "1"
    "有下列行为之一的，由公安机关处二百元以上一千元以下罚款，或者处十日以下拘留，有违法所得的，没收违法所得：").literalModel
    "两类较重违法行为触发二百至一千元罚款或十日以下拘留及没收违法所得。"
    "定位第17条第1款引导句（两项明细由 art17ActsMapping 覆盖），规则见 art17Sanction。"
    [.art17p1Penalty]

@[legal_model] def nvArt17p1Map : LegalModel.EnumerationMapping nvArt17p1Model :=
  nvArt17p1Model.mapSingleExplicit
    "有下列行为之一的，由公安机关处二百元以上一千元以下罚款，或者处十日以下拘留，有违法所得的，没收违法所得："
    [.art17p1Penalty]

@[norm_projection] def nvArt17p1Projection : LegalModel.EnumerationProjection nvArt17p1Model :=
  nvArt17p1Map.statement .penalty "公安机关"
    (decode := nvArt17p1Map.decodeExact
      "处二百元以上一千元以下罚款，或者处十日以下拘留，有违法所得的，没收违法所得"
      "有下列行为之一的，由公安机关处二百元以上一千元以下罚款，或者处十日以下拘留，有违法所得的，没收违法所得：")
    (prerequisites := ["有下列行为之一：冒用他人居民身份证或者使用骗领的居民身份证、购买出售使用伪造变造的居民身份证"])
    (quantityConstraint := some "二百元以上一千元以下罚款；十日以下拘留")

-- 第17条第1款第（一）至（二）项原文映射（上游 N 抽取未单列各子项引文，确保零实质字符遗漏）
@[legal_model] def nvArt17p1Item1Model : LegalModel (List FinalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 17) "1.1"
    "（一）冒用他人居民身份证或者使用骗领的居民身份证的；").literalModel
    "对应 Art17Act.impersonateOrUseFraudCard。"
    "定位第17条第1款第（一）项原文。" [.art17p1Item1]

@[legal_model] def nvArt17p1Item1Map : LegalModel.EnumerationMapping nvArt17p1Item1Model :=
  nvArt17p1Item1Model.mapSingleExplicit
    "（一）冒用他人居民身份证或者使用骗领的居民身份证的；" [.art17p1Item1]

@[legal_model] def nvArt17p1Item2Model : LegalModel (List FinalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 17) "1.2"
    "（二）购买、出售、使用伪造、变造的居民身份证的。").literalModel
    "对应 Art17Act.tradeOrUseForgedAlteredCard。"
    "定位第17条第1款第（二）项原文。" [.art17p1Item2]

@[legal_model] def nvArt17p1Item2Map : LegalModel.EnumerationMapping nvArt17p1Item2Model :=
  nvArt17p1Item2Model.mapSingleExplicit
    "（二）购买、出售、使用伪造、变造的居民身份证的。" [.art17p1Item2]

@[legal_model] def nvArt17p2Model : LegalModel (List FinalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 17) "2"
    "伪造、变造的居民身份证和骗领的居民身份证，由公安机关予以收缴。").literalModel
    "伪造、变造和骗领的居民身份证由公安机关收缴。"
    "定位第17条第2款，规则见 art17CardSeizure。" [.art17p2Seize]

@[legal_model] def nvArt17p2Map : LegalModel.EnumerationMapping nvArt17p2Model :=
  nvArt17p2Model.mapSingleExplicit
    "伪造、变造的居民身份证和骗领的居民身份证，由公安机关予以收缴。" [.art17p2Seize]

@[norm_projection] def nvArt17p2Projection : LegalModel.EnumerationProjection nvArt17p2Model :=
  nvArt17p2Map.statement .penalty "公安机关"
    (decode := nvArt17p2Map.decodeExact
      "予以收缴" "伪造、变造的居民身份证和骗领的居民身份证，由公安机关予以收缴。")
    (prerequisites := ["伪造、变造的居民身份证和骗领的居民身份证"])

@[legal_model] def nvArt18p1Model : LegalModel (List FinalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 18) "1"
    "伪造、变造居民身份证的，依法追究刑事责任。").literalModel
    "伪造、变造居民身份证依法追究刑事责任。"
    "定位第18条第1款，规则见 art18ForgeAlterCrime。" [.art18p1ForgeCrime]

@[legal_model] def nvArt18p1Map : LegalModel.EnumerationMapping nvArt18p1Model :=
  nvArt18p1Model.mapSingleExplicit
    "伪造、变造居民身份证的，依法追究刑事责任。" [.art18p1ForgeCrime]

@[norm_projection] def nvArt18p1Projection : LegalModel.EnumerationProjection nvArt18p1Model :=
  nvArt18p1Map.statement .penalty "伪造、变造居民身份证的行为人"
    (decode := nvArt18p1Map.decodeExact
      "依法追究刑事责任" "伪造、变造居民身份证的，依法追究刑事责任。")
    (prerequisites := ["伪造、变造居民身份证"])

@[legal_model] def nvArt18p2Model : LegalModel (List FinalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 18) "2"
    "有本法第十六条、第十七条所列行为之一，从事犯罪活动的，依法追究刑事责任。").literalModel
    "实施第16条、第17条所列行为之一并从事犯罪活动的依法追究刑事责任。"
    "定位第18条第2款，规则见 art18CriminalActivity。" [.art18p2ActivityCrime]

@[legal_model] def nvArt18p2Map : LegalModel.EnumerationMapping nvArt18p2Model :=
  nvArt18p2Model.mapSingleExplicit
    "有本法第十六条、第十七条所列行为之一，从事犯罪活动的，依法追究刑事责任。"
    [.art18p2ActivityCrime]

@[norm_projection] def nvArt18p2Projection : LegalModel.EnumerationProjection nvArt18p2Model :=
  nvArt18p2Map.statement .penalty "有本法第十六条、第十七条所列行为之一并从事犯罪活动的行为人"
    (decode := nvArt18p2Map.decodeExact
      "依法追究刑事责任"
      "有本法第十六条、第十七条所列行为之一，从事犯罪活动的，依法追究刑事责任。")
    (prerequisites := ["有本法第十六条、第十七条所列行为之一", "从事犯罪活动"])

@[legal_model] def nvArt20p1Model : LegalModel (List FinalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 20) "1"
    "人民警察有下列行为之一的，根据情节轻重，依法给予行政处分；构成犯罪的，依法追究刑事责任：").literalModel
    "人民警察实施五类履职违法行为之一依法给予行政处分或追究刑事责任。"
    "定位第20条第1款引导句（五项明细由 policeMisconductsMapping 覆盖），规则见 policeMisconductLiability。"
    [.art20p1PolicePenalty]

@[legal_model] def nvArt20p1Map : LegalModel.EnumerationMapping nvArt20p1Model :=
  nvArt20p1Model.mapSingleExplicit
    "人民警察有下列行为之一的，根据情节轻重，依法给予行政处分；构成犯罪的，依法追究刑事责任："
    [.art20p1PolicePenalty]

@[norm_projection] def nvArt20p1Projection : LegalModel.EnumerationProjection nvArt20p1Model :=
  nvArt20p1Map.statement .penalty "人民警察"
    (decode := nvArt20p1Map.decodeExact
      "根据情节轻重，依法给予行政处分；构成犯罪的，依法追究刑事责任"
      "人民警察有下列行为之一的，根据情节轻重，依法给予行政处分；构成犯罪的，依法追究刑事责任：")
    (prerequisites := ["有下列行为之一：利用制作发放查验居民身份证的便利收受他人财物或者谋取其他利益、非法变更公民身份号码或者在居民身份证上登载本法第三条第一款规定项目以外的信息或者故意登载虚假信息、无正当理由不在法定期限内发放居民身份证、违反规定查验扣押居民身份证侵害公民合法权益、泄露因制作发放查验扣押居民身份证而知悉的公民个人信息侵害公民合法权益"])

-- 第20条第1款第（一）至（五）项原文映射（上游 N 抽取未单列各子项引文，确保零实质字符遗漏）
@[legal_model] def nvArt20p1Item1Model : LegalModel (List FinalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 20) "1.1"
    "（一）利用制作、发放、查验居民身份证的便利，收受他人财物或者谋取其他利益的；").literalModel
    "对应 PoliceMisconduct.briberyOrGain。"
    "定位第20条第1款第（一）项原文。" [.art20p1Item1]

@[legal_model] def nvArt20p1Item1Map : LegalModel.EnumerationMapping nvArt20p1Item1Model :=
  nvArt20p1Item1Model.mapSingleExplicit
    "（一）利用制作、发放、查验居民身份证的便利，收受他人财物或者谋取其他利益的；"
    [.art20p1Item1]

@[legal_model] def nvArt20p1Item2Model : LegalModel (List FinalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 20) "1.2"
    "（二）非法变更公民身份号码，或者在居民身份证上登载本法第三条第一款规定项目以外的信息或者故意登载虚假信息的；").literalModel
    "对应 PoliceMisconduct.unlawfulIdOrDataEntry。"
    "定位第20条第1款第（二）项原文。" [.art20p1Item2]

@[legal_model] def nvArt20p1Item2Map : LegalModel.EnumerationMapping nvArt20p1Item2Model :=
  nvArt20p1Item2Model.mapSingleExplicit
    "（二）非法变更公民身份号码，或者在居民身份证上登载本法第三条第一款规定项目以外的信息或者故意登载虚假信息的；"
    [.art20p1Item2]

@[legal_model] def nvArt20p1Item3Model : LegalModel (List FinalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 20) "1.3"
    "（三）无正当理由不在法定期限内发放居民身份证的；").literalModel
    "对应 PoliceMisconduct.unjustifiedDelay。"
    "定位第20条第1款第（三）项原文。" [.art20p1Item3]

@[legal_model] def nvArt20p1Item3Map : LegalModel.EnumerationMapping nvArt20p1Item3Model :=
  nvArt20p1Item3Model.mapSingleExplicit
    "（三）无正当理由不在法定期限内发放居民身份证的；" [.art20p1Item3]

@[legal_model] def nvArt20p1Item4Model : LegalModel (List FinalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 20) "1.4"
    "（四）违反规定查验、扣押居民身份证，侵害公民合法权益的；").literalModel
    "对应 PoliceMisconduct.unlawfulInspectOrSeizeHarm。"
    "定位第20条第1款第（四）项原文。" [.art20p1Item4]

@[legal_model] def nvArt20p1Item4Map : LegalModel.EnumerationMapping nvArt20p1Item4Model :=
  nvArt20p1Item4Model.mapSingleExplicit
    "（四）违反规定查验、扣押居民身份证，侵害公民合法权益的；" [.art20p1Item4]

@[legal_model] def nvArt20p1Item5Model : LegalModel (List FinalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 20) "1.5"
    "（五）泄露因制作、发放、查验、扣押居民身份证而知悉的公民个人信息，侵害公民合法权益的。").literalModel
    "对应 PoliceMisconduct.unlawfulDisclosureHarm。"
    "定位第20条第1款第（五）项原文。" [.art20p1Item5]

@[legal_model] def nvArt20p1Item5Map : LegalModel.EnumerationMapping nvArt20p1Item5Model :=
  nvArt20p1Item5Model.mapSingleExplicit
    "（五）泄露因制作、发放、查验、扣押居民身份证而知悉的公民个人信息，侵害公民合法权益的。"
    [.art20p1Item5]

@[legal_model] def nvArt21p1FeeModel : LegalModel (List FinalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 21) "1"
    "公民申请领取、换领、补领居民身份证，应当缴纳证件工本费。").literalModel
    "三类办证申请原则上应缴纳证件工本费。"
    "定位第21条第1款前句，规则见 cardFeeRule。" [.art21p1CitizenFee]

@[legal_model] def nvArt21p1FeeMap : LegalModel.EnumerationMapping nvArt21p1FeeModel :=
  nvArt21p1FeeModel.mapSingleExplicit
    "公民申请领取、换领、补领居民身份证，应当缴纳证件工本费。" [.art21p1CitizenFee]

@[norm_projection] def nvArt21p1FeeProjection : LegalModel.EnumerationProjection nvArt21p1FeeModel :=
  nvArt21p1FeeMap.statement .duty "公民"
    (decode := nvArt21p1FeeMap.decodeExact
      "缴纳证件工本费" "公民申请领取、换领、补领居民身份证，应当缴纳证件工本费。")
    (prerequisites := ["申请领取、换领、补领居民身份证"])

@[legal_model] def nvArt21p1StdModel : LegalModel (List FinalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 21) "1"
    "居民身份证工本费标准，由国务院价格主管部门会同国务院财政部门核定。").literalModel
    "国务院价格主管部门会同国务院财政部门核定工本费标准。"
    "定位第21条第1款后句。" [.art21p1FeeStandard]

@[legal_model] def nvArt21p1StdMap : LegalModel.EnumerationMapping nvArt21p1StdModel :=
  nvArt21p1StdModel.mapSingleExplicit
    "居民身份证工本费标准，由国务院价格主管部门会同国务院财政部门核定。" [.art21p1FeeStandard]

@[norm_projection] def nvArt21p1StdProjection : LegalModel.EnumerationProjection nvArt21p1StdModel :=
  nvArt21p1StdMap.statement .authority "国务院价格主管部门会同国务院财政部门"
    (decode := nvArt21p1StdMap.decodeExact
      "核定居民身份证工本费标准"
      "居民身份证工本费标准，由国务院价格主管部门会同国务院财政部门核定。")

-- 上游 N-fidelity 缺陷留痕（第21条第2款 i_40[0] 与 i_40[1]）：
-- 上游 CnLawNational.N.Administrative.S042 将「对……免收工本费」「对……可以减收工本费」的
-- 受惠居民主体倒置为施动者 `who`（尤其 i_40[1] 将「其他生活确有困难的居民」标为享有
-- 「可以减收工本费」的 `.permission` 主体）。为恪守学术诚实，以下两句仅保留逐字原文
-- `EnumerationMapping` 而不添加失真 `@[norm_projection]`，如实呈现 `partial`。
@[legal_model] def nvArt21p2ExemptModel : LegalModel (List FinalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 21) "2"
    "对城市中领取最低生活保障金的居民、农村中有特殊生活困难的居民，在其初次申请领取和换领居民身份证时，免收工本费。").literalModel
    "城市低保与农村特困居民初次申领和换领时由收费机关免收工本费。"
    "定位第21条第2款第1句原文；上游 N 存在主体/受惠者倒置，暂不声明 norm_projection。"
    [.art21p2ExemptVerbatim]

@[legal_model] def nvArt21p2ExemptMap : LegalModel.EnumerationMapping nvArt21p2ExemptModel :=
  nvArt21p2ExemptModel.mapSingleExplicit
    "对城市中领取最低生活保障金的居民、农村中有特殊生活困难的居民，在其初次申请领取和换领居民身份证时，免收工本费。"
    [.art21p2ExemptVerbatim]

@[legal_model] def nvArt21p2ReduceModel : LegalModel (List FinalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 21) "2"
    "对其他生活确有困难的居民，在其初次申请领取和换领居民身份证时，可以减收工本费。").literalModel
    "其他生活确有困难居民初次申领和换领时由收费机关可以减收工本费。"
    "定位第21条第2款第2句原文；上游 N 存在主体/受惠者倒置，暂不声明 norm_projection。"
    [.art21p2ReduceVerbatim]

@[legal_model] def nvArt21p2ReduceMap : LegalModel.EnumerationMapping nvArt21p2ReduceModel :=
  nvArt21p2ReduceModel.mapSingleExplicit
    "对其他生活确有困难的居民，在其初次申请领取和换领居民身份证时，可以减收工本费。"
    [.art21p2ReduceVerbatim]

@[legal_model] def nvArt21p2RulesModel : LegalModel (List FinalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 21) "2"
    "免收和减收工本费的具体办法，由国务院财政部门会同国务院价格主管部门规定。").literalModel
    "免收和减收工本费具体办法由国务院财政部门会同国务院价格主管部门规定。"
    "定位第21条第2款第3句。" [.art21p2ReliefRules]

@[legal_model] def nvArt21p2RulesMap : LegalModel.EnumerationMapping nvArt21p2RulesModel :=
  nvArt21p2RulesModel.mapSingleExplicit
    "免收和减收工本费的具体办法，由国务院财政部门会同国务院价格主管部门规定。"
    [.art21p2ReliefRules]

@[norm_projection] def nvArt21p2RulesProjection : LegalModel.EnumerationProjection nvArt21p2RulesModel :=
  nvArt21p2RulesMap.statement .authority "国务院财政部门会同国务院价格主管部门"
    (decode := nvArt21p2RulesMap.decodeExact
      "规定免收和减收工本费的具体办法"
      "免收和减收工本费的具体办法，由国务院财政部门会同国务院价格主管部门规定。")

@[legal_model] def nvArt21p3Model : LegalModel (List FinalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 21) "3"
    "公安机关收取的居民身份证工本费，全部上缴国库。").literalModel
    "公安机关收取的居民身份证工本费须全部上缴国库。"
    "定位第21条第3款，规则见 treasuryRemittance。" [.art21p3Treasury]

@[legal_model] def nvArt21p3Map : LegalModel.EnumerationMapping nvArt21p3Model :=
  nvArt21p3Model.mapSingleExplicit
    "公安机关收取的居民身份证工本费，全部上缴国库。" [.art21p3Treasury]

@[norm_projection] def nvArt21p3Projection : LegalModel.EnumerationProjection nvArt21p3Model :=
  nvArt21p3Map.statement .duty "公安机关"
    (decode := nvArt21p3Map.decodeExact
      "将收取的居民身份证工本费全部上缴国库"
      "公安机关收取的居民身份证工本费，全部上缴国库。")

@[legal_model] def nvArt22p1Model : LegalModel (List FinalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 22) "1"
    "现役的人民解放军军人、人民武装警察申请领取和发放居民身份证的具体办法，由国务院和中央军事委员会另行规定。").literalModel
    "现役人民解放军军人及人民武装警察办证办法由国务院和中央军委另行规定。"
    "定位第22条第1款，规则见 militarySpecialRule。" [.art22p1Military]

@[legal_model] def nvArt22p1Map : LegalModel.EnumerationMapping nvArt22p1Model :=
  nvArt22p1Model.mapSingleExplicit
    "现役的人民解放军军人、人民武装警察申请领取和发放居民身份证的具体办法，由国务院和中央军事委员会另行规定。"
    [.art22p1Military]

@[norm_projection] def nvArt22p1Projection : LegalModel.EnumerationProjection nvArt22p1Model :=
  nvArt22p1Map.statement .other "国务院和中央军事委员会"
    (decode := nvArt22p1Map.decodeExact
      "另行规定现役的人民解放军军人、人民武装警察申请领取和发放居民身份证的具体办法"
      "现役的人民解放军军人、人民武装警察申请领取和发放居民身份证的具体办法，由国务院和中央军事委员会另行规定。")

@[legal_model] def nvArt23p1Model : LegalModel (List FinalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 23) "1"
    "本法自2004年1月1日起施行，《中华人民共和国居民身份证条例》同时废止。").literalModel
    "明确本法2004年1月1日施行并同时废止旧居民身份证条例。"
    "定位第23条第1款施行与废止条款。" [.art23p1Effective]

@[legal_model] def nvArt23p1Map : LegalModel.EnumerationMapping nvArt23p1Model :=
  nvArt23p1Model.mapSingleExplicit
    "本法自2004年1月1日起施行，《中华人民共和国居民身份证条例》同时废止。" [.art23p1Effective]

@[norm_projection] def nvArt23p1Projection : LegalModel.EnumerationProjection nvArt23p1Model :=
  nvArt23p1Map.statement .effect "本法"
    (decode := nvArt23p1Map.decodeExact
      "自2004年1月1日起施行，《中华人民共和国居民身份证条例》同时废止"
      "本法自2004年1月1日起施行，《中华人民共和国居民身份证条例》同时废止。")
    (proceduralTiming := some "2004年1月1日")

@[legal_model] def nvArt23p2StopModel : LegalModel (List FinalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 23) "2"
    "依照《中华人民共和国居民身份证条例》领取的居民身份证，自2013年1月1日起停止使用。").literalModel
    "依照旧条例领取的一代居民身份证自2013年1月1日起停止使用。"
    "定位第23条第2款前句，规则见 transitionalCardValidity。" [.art23p2OldStop]

@[legal_model] def nvArt23p2StopMap : LegalModel.EnumerationMapping nvArt23p2StopModel :=
  nvArt23p2StopModel.mapSingleExplicit
    "依照《中华人民共和国居民身份证条例》领取的居民身份证，自2013年1月1日起停止使用。"
    [.art23p2OldStop]

@[norm_projection] def nvArt23p2StopProjection : LegalModel.EnumerationProjection nvArt23p2StopModel :=
  nvArt23p2StopMap.statement .effect "居民身份证"
    (decode := nvArt23p2StopMap.decodeExact
      "依照《中华人民共和国居民身份证条例》领取的居民身份证停止使用"
      "依照《中华人民共和国居民身份证条例》领取的居民身份证，自2013年1月1日起停止使用。")
    (proceduralTiming := some "2013年1月1日")

@[legal_model] def nvArt23p2ValidModel : LegalModel (List FinalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 23) "2"
    "依照本法在2012年1月1日以前领取的居民身份证，在其有效期内，继续有效。").literalModel
    "依照本法在2012年1月1日以前领取的居民身份证在其有效期内继续有效。"
    "定位第23条第2款后句，规则见 transitionalCardValidity。" [.art23p2Pre2012Valid]

@[legal_model] def nvArt23p2ValidMap : LegalModel.EnumerationMapping nvArt23p2ValidModel :=
  nvArt23p2ValidModel.mapSingleExplicit
    "依照本法在2012年1月1日以前领取的居民身份证，在其有效期内，继续有效。"
    [.art23p2Pre2012Valid]

@[norm_projection] def nvArt23p2ValidProjection : LegalModel.EnumerationProjection nvArt23p2ValidModel :=
  nvArt23p2ValidMap.statement .effect "居民身份证"
    (decode := nvArt23p2ValidMap.decodeExact
      "依照本法在2012年1月1日以前领取的居民身份证继续有效"
      "依照本法在2012年1月1日以前领取的居民身份证，在其有效期内，继续有效。")
    (prerequisites := ["依照本法在2012年1月1日以前领取"])
    (proceduralTiming := some "在其有效期内")

@[legal_model] def nvArt23p3Model : LegalModel (List FinalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 23) "3"
    "国家决定换发新一代居民身份证后，原居民身份证的停止使用日期由国务院决定。").literalModel
    "国家决定换发新一代居民身份证后，由国务院决定原居民身份证停止使用日期。"
    "定位第23条第3款，规则见 newGenCutoffAuthority。" [.art23p3StateCouncilStop]

@[legal_model] def nvArt23p3Map : LegalModel.EnumerationMapping nvArt23p3Model :=
  nvArt23p3Model.mapSingleExplicit
    "国家决定换发新一代居民身份证后，原居民身份证的停止使用日期由国务院决定。"
    [.art23p3StateCouncilStop]

@[norm_projection] def nvArt23p3Projection : LegalModel.EnumerationProjection nvArt23p3Model :=
  nvArt23p3Map.statement .effect "国务院"
    (decode := nvArt23p3Map.decodeExact
      "决定原居民身份证的停止使用日期"
      "国家决定换发新一代居民身份证后，原居民身份证的停止使用日期由国务院决定。")
    (prerequisites := ["国家决定换发新一代居民身份证后"])

end CnLaw.Semantics.Administrative.IdentityCard.LiabilityAndFinal
