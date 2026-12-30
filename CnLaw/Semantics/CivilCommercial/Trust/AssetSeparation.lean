import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 信托财产独立、委托人受益身份与跨财产抵销
《中华人民共和国信托法》（2001-04-28 通过，2001-10-01 施行）第15、16、18条。
https://www.ssf.gov.cn/portal/zcfg/zcfg/webinfo/2008/06/1632636003839704.htm

第15、16条限事件前已有效存续的单一信托。第18条核同一受托人拟抵销的
一对债权债务，第2款分别查两项信托财产的委托人。委托人与受托人身份重合时
不据此给出竞合顺位。区分财产归入与受益权归入。
-/

namespace CnLaw.Semantics.Trust.AssetSeparation
open CnLaw CnLaw.Organization

@[legal_source] def art15p1 : LawSource.SourceText :=
  .inEdition ⟨"cn_03_016", "2001-04-28"⟩ 15 "1"
    "信托财产与委托人未设立信托的其他财产相区别。设立信托后，委托人死亡或者依法解散、被依法撤销、被宣告破产时，委托人是唯一受益人的，信托终止，信托财产作为其遗产或者清算财产；委托人不是唯一受益人的，信托存续，信托财产不作为其遗产或者清算财产；但作为共同受益人的委托人死亡或者依法解散、被依法撤销、被宣告破产时，其信托受益权作为其遗产或者清算财产。"

@[legal_source] def art16p1 : LawSource.SourceText :=
  .inEdition ⟨"cn_03_016", "2001-04-28"⟩ 16 "1"
    "信托财产与属于受托人所有的财产（以下简称固有财产）相区别，不得归入受托人的固有财产或者成为固有财产的一部分。"

@[legal_source] def art16p2 : LawSource.SourceText :=
  .inEdition ⟨"cn_03_016", "2001-04-28"⟩ 16 "2"
    "受托人死亡或者依法解散、被依法撤销、被宣告破产而终止，信托财产不属于其遗产或者清算财产。"

@[legal_source] def art18p1 : LawSource.SourceText :=
  .inEdition ⟨"cn_03_016", "2001-04-28"⟩ 18 "1"
    "受托人管理运用、处分信托财产所产生的债权，不得与其固有财产产生的债务相抵销。"

@[legal_source] def art18p2 : LawSource.SourceText :=
  .inEdition ⟨"cn_03_016", "2001-04-28"⟩ 18 "2"
    "受托人管理运用、处分不同委托人的信托财产所产生的债权债务，不得相互抵销。"

/-- 委托人就本信托所处的受益地位，未查清用外层 none。 -/
@[legal_model, legal_non_action] inductive Position where
  | sole
  | shared
  | outside
  deriving DecidableEq, Repr

@[legal_model] def positions : LegalModel (List Position) :=
  art15p1.literalModel "唯一、共同、本人不受益三种互斥地位。"
    "非唯一受益人一支经但书分出共同受益人，剩余情形为本人不受益。"
    [.sole, .shared, .outside]

@[legal_model] def positionTerms : LegalModel.EnumerationMapping positions :=
  positions.mapEntries [("委托人是唯一受益人的", [.sole]),
    ("委托人不是唯一受益人的", [.shared, .outside])]

/-- 依次为因本事件终止、信托财产入遗产或清算财产、
共同受益人的受益权按本条但书归入。最后一项不判断其他人受益权的归属。 -/
@[legal_model] def succession : LegalModel
    (FactStatus → Option Position → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art15p1
     methods := [.literal]
     conclusion := "委托人为唯一受益人时信托终止并归入财产。共同受益时信托存续，只归入其受益权。"
     scopeNote := "信托财产与委托人的其他财产已分开。仅判本事件后果，不排除其他终止事由。"
     externalFacts := ["设立后委托人死亡、依法解散、被依法撤销或被宣告破产之一。", "该时点的受益地位。"] },
   fun event role =>
     match role with
     | some .sole => (event, event, .negated)
     | some .shared => (.negated, .negated, event)
     | some .outside => (.negated, .negated, .negated)
     | none =>
       let possible := event.and .undetermined
       (possible, possible, possible)⟩

theorem sole_estate (e : FactStatus) :
    succession.expected e (some .sole) = (e, e, .negated) := rfl

theorem shared_estate (e : FactStatus) :
    succession.expected e (some .shared) = (.negated, .negated, e) := rfl

theorem not_beneficiary (e : FactStatus) :
    succession.expected e (some .outside) = (.negated, .negated, .negated) := rfl

theorem event_not_proved (e : FactStatus) :
    succession.expected e none =
      if e = .negated then (.negated, .negated, .negated)
      else (.undetermined, .undetermined, .undetermined) := by
  cases e <;> decide

theorem separate_interests (e : FactStatus) (p : Option Position) :
    (succession.expected e p).2.1 = .established →
    (succession.expected e p).2.2 = .negated := by
  cases p with
  | none => cases e <;> decide
  | some pos => cases pos <;> cases e <;> decide

@[legal_model] def segregationBreach : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art16p1
     methods := [.literal]
     conclusion := "信托财产不得全部或部分归入受托人的固有财产。"
     scopeNote := "判断归入行为是否触犯该禁令，不推定物权变动或赔偿责任。"
     externalFacts := ["标的是否信托财产、是否已全部或部分归入受托人的固有财产。"] },
   fun asset included => asset.and included⟩

theorem segregation_exact (a i : FactStatus) :
    (segregationBreach.expected a i = .established ↔ a = .established ∧ i = .established) ∧
    (segregationBreach.expected a i = .negated ↔ a = .negated ∨ i = .negated) := by
  cases a <;> cases i <;> decide

@[legal_model] def estateExclusion : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art16p2
     methods := [.literal]
     conclusion := "受托人因列举原因终止时，信托财产排除在其遗产或清算财产之外。"
     scopeNote := "判断第16条第2款是否适用，不能将不适用倒推成归入。"
     externalFacts := ["标的为信托财产、受托人已因本款列举情形终止。"] },
   fun asset ended => asset.and ended⟩

theorem trustee_estate (a e : FactStatus) :
    estateExclusion.expected a e =
      if a = .negated ∨ e = .negated then .negated
      else if a = .established ∧ e = .established then .established else .undetermined := by
  cases a <;> cases e <;> decide

@[legal_model] def ownDebtBar : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art18p1
     methods := [.literal]
     conclusion := "管理运用、处分信托财产所生债权不得与受托人固有财产所生债务相抵销。"
     scopeNote := "不倒置债权债务的方向。"
     externalFacts := ["同一受托人就该债权、债务的两类来源。"] },
   fun trustClaim privateDebt => trustClaim.and privateDebt⟩

theorem private_debt (c d : FactStatus) :
    (ownDebtBar.expected c d = .established ↔ c = .established ∧ d = .established) ∧
    (ownDebtBar.expected c d = .negated ↔ c = .negated ∨ d = .negated) := by
  cases c <;> cases d <;> decide

/-- 参数是两项信托财产各自的委托人身份编号，不能拿信托编号代替。 -/
@[legal_model] def distinctSettlors : LegalModel (Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := art18p2
     methods := [.literal]
     conclusion := "同一受托人管理运用、处分不同委托人信托财产所生的债权债务不得相互抵销。"
     scopeNote := "仅核第2款禁令。委托人相同只排除该禁令，不能推出允许抵销。"
     externalFacts := ["同一受托人拟相互抵销的债权债务均来自信托事务。", "每项财产对应一个委托人，编号同人同号。"] },
   fun left right =>
     match left, right with
     | some x, some y => if x = y then .negated else .established
     | _, _ => .undetermined⟩

theorem cross_debt (x y : Nat) :
    distinctSettlors.expected (some x) (some y) = .established ↔ x ≠ y := by
  by_cases h : x = y <;> simp [distinctSettlors, h]

theorem same_settlor (x : Nat) :
    distinctSettlors.expected (some x) (some x) = .negated := by
  simp [distinctSettlors]

theorem unknown_identity (x : Option Nat) :
    distinctSettlors.expected none x = .undetermined ∧
    distinctSettlors.expected x none = .undetermined := by
  cases x <;> exact ⟨rfl, rfl⟩

/-! ## 逐款核验

下列枚举区分同款中的规范分量。逐字匹配抽取记录后，再用对应原文解码。
这些投影核对文本覆盖，具体事实如何改变结论由上面的函数和定理约束。 -/

@[legal_model, legal_non_action] inductive Clause where
  | settlorEstate
  | segregation
  | trusteeEstate
  | privateSetoff
  | crossSetoff
  deriving DecidableEq, Repr

@[legal_model] def settlorEstateText : LegalModel (List Clause) :=
  art15p1.literalModel "信托财产与委托人未设立信托的其他财产相区别。设立信托后，委托人死亡或者依法解散、被依法撤销、被宣告破产时，委托人是唯一受益人的，信托终止，信托财产作为其遗产或者清算财产；委托人不是唯一受益人的，信托存续，信托财产不作为其遗产或者清算财产；但作为共同受益人的委托人死亡或者依法解散、被依法撤销、被宣告破产时，其信托受益权作为其遗产或者清算财产"
    "仅核第15条第1款中本分量的文本对应。" [.settlorEstate]

@[legal_model] def settlorEstateMap : LegalModel.EnumerationMapping settlorEstateText :=
  settlorEstateText.mapSingleExplicit "信托财产与委托人未设立信托的其他财产相区别。设立信托后，委托人死亡或者依法解散、被依法撤销、被宣告破产时，委托人是唯一受益人的，信托终止，信托财产作为其遗产或者清算财产；委托人不是唯一受益人的，信托存续，信托财产不作为其遗产或者清算财产；但作为共同受益人的委托人死亡或者依法解散、被依法撤销、被宣告破产时，其信托受益权作为其遗产或者清算财产" [.settlorEstate]

@[norm_projection] def settlorEstateProjection : LegalModel.EnumerationProjection settlorEstateText :=
  settlorEstateMap.statement .effect "信托财产"
    (decode := settlorEstateMap.decodeExact
      "信托财产与委托人未设立信托的其他财产相区别；委托人死亡或者依法解散、被依法撤销、被宣告破产时，信托财产是否作为遗产或清算财产依是否为唯一受益人而定"
      "信托财产与委托人未设立信托的其他财产相区别。设立信托后，委托人死亡或者依法解散、被依法撤销、被宣告破产时，委托人是唯一受益人的，信托终止，信托财产作为其遗产或者清算财产；委托人不是唯一受益人的，信托存续，信托财产不作为其遗产或者清算财产；但作为共同受益人的委托人死亡或者依法解散、被依法撤销、被宣告破产时，其信托受益权作为其遗产或者清算财产")
    (prerequisites := ["设立信托后，委托人死亡或者依法解散、被依法撤销、被宣告破产"])
    (exceptions := ["委托人不是唯一受益人的，信托存续，信托财产不作为其遗产或者清算财产", "作为共同受益人的委托人死亡或者依法解散、被依法撤销、被宣告破产时，其信托受益权作为其遗产或者清算财产"])

@[legal_model] def segregationText : LegalModel (List Clause) :=
  art16p1.literalModel "信托财产与属于受托人所有的财产（以下简称固有财产）相区别，不得归入受托人的固有财产或者成为固有财产的一部分"
    "仅核第16条第1款中本分量的文本对应。" [.segregation]

@[legal_model] def segregationMap : LegalModel.EnumerationMapping segregationText :=
  segregationText.mapSingleExplicit "信托财产与属于受托人所有的财产（以下简称固有财产）相区别，不得归入受托人的固有财产或者成为固有财产的一部分" [.segregation]

@[norm_projection] def segregationProjection : LegalModel.EnumerationProjection segregationText :=
  segregationMap.statement .prohibition "任何主体"
    (decode := segregationMap.decodeExact
      "不得将信托财产归入受托人的固有财产或者成为固有财产的一部分"
      "信托财产与属于受托人所有的财产（以下简称固有财产）相区别，不得归入受托人的固有财产或者成为固有财产的一部分")

@[legal_model] def trusteeEstateText : LegalModel (List Clause) :=
  art16p2.literalModel "受托人死亡或者依法解散、被依法撤销、被宣告破产而终止，信托财产不属于其遗产或者清算财产"
    "仅核第16条第2款中本分量的文本对应。" [.trusteeEstate]

@[legal_model] def trusteeEstateMap : LegalModel.EnumerationMapping trusteeEstateText :=
  trusteeEstateText.mapSingleExplicit "受托人死亡或者依法解散、被依法撤销、被宣告破产而终止，信托财产不属于其遗产或者清算财产" [.trusteeEstate]

@[norm_projection] def trusteeEstateProjection : LegalModel.EnumerationProjection trusteeEstateText :=
  trusteeEstateMap.statement .effect "信托财产"
    (decode := trusteeEstateMap.decodeExact
      "信托财产不属于受托人的遗产或者清算财产"
      "受托人死亡或者依法解散、被依法撤销、被宣告破产而终止，信托财产不属于其遗产或者清算财产")
    (prerequisites := ["受托人死亡或者依法解散、被依法撤销、被宣告破产而终止"])

@[legal_model] def privateSetoffText : LegalModel (List Clause) :=
  art18p1.literalModel "受托人管理运用、处分信托财产所产生的债权，不得与其固有财产产生的债务相抵销"
    "仅核第18条第1款中本分量的文本对应。" [.privateSetoff]

@[legal_model] def privateSetoffMap : LegalModel.EnumerationMapping privateSetoffText :=
  privateSetoffText.mapSingleExplicit "受托人管理运用、处分信托财产所产生的债权，不得与其固有财产产生的债务相抵销" [.privateSetoff]

@[norm_projection] def privateSetoffProjection : LegalModel.EnumerationProjection privateSetoffText :=
  privateSetoffMap.statement .prohibition "受托人"
    (decode := privateSetoffMap.decodeExact
      "不得将管理运用、处分信托财产所产生的债权与其固有财产产生的债务相抵销"
      "受托人管理运用、处分信托财产所产生的债权，不得与其固有财产产生的债务相抵销")

@[legal_model] def crossSetoffText : LegalModel (List Clause) :=
  art18p2.literalModel "受托人管理运用、处分不同委托人的信托财产所产生的债权债务，不得相互抵销"
    "仅核第18条第2款中本分量的文本对应。" [.crossSetoff]

@[legal_model] def crossSetoffMap : LegalModel.EnumerationMapping crossSetoffText :=
  crossSetoffText.mapSingleExplicit "受托人管理运用、处分不同委托人的信托财产所产生的债权债务，不得相互抵销" [.crossSetoff]

@[norm_projection] def crossSetoffProjection : LegalModel.EnumerationProjection crossSetoffText :=
  crossSetoffMap.statement .prohibition "受托人"
    (decode := crossSetoffMap.decodeExact
      "不得将管理运用、处分不同委托人的信托财产所产生的债权债务相互抵销"
      "受托人管理运用、处分不同委托人的信托财产所产生的债权债务，不得相互抵销")

end CnLaw.Semantics.Trust.AssetSeparation
