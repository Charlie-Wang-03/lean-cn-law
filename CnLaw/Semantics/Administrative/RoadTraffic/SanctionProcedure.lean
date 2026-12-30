import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Administrative.RoadTraffic.VehicleMeasures
import CnLaw.Semantics.Administrative.TrafficEnforcement.OfficerLiability
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国道路交通安全法》处罚条件、现场程序和裁决权限
2021-04-29 施行的第三次修正文本，第98、99、107、108、110、111条（第107条仅作对照）。
https://jtgl.beijing.gov.cn/jgj/jgxx/flfg/fl/205308/index.html

按同一事件逐项核对。先查车辆、罚款和并处条件，再分开核对决定、收缴和裁决。
金额用分。否定仅指该项条件不成立。证据冲突按未核定输入，不能从单项结果推出完整处罚。
-/

namespace CnLaw.Semantics.Administrative.RoadTraffic.SanctionProcedure
open CnLaw CnLaw.Organization

open CnLaw.Semantics.RoadTraffic.VehicleMeasures
open CnLaw.Semantics.TrafficEnforcement.OfficerLiability

/-- 沿用原违法和现时扣留判断，另核并处罚款是否为保费的两倍。 -/
@[legal_model] def uninsured :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Option Nat → Nat →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := insuranceHold.reading.source
     methods := [.literal]
     conclusion := "补保终止本款扣留依据，不消去原违法的并处罚款。"
     scopeNote := "只核公安机关交通管理部门的本款依据，主体未确认时不作处置判断。"
     externalFacts := ["身份、原未依法投保、其后已依规投保、最低责任限额应缴保险费、拟罚款。"] },
   fun owner manager breach cured premium fine =>
     let hold := insuranceHold.expected owner manager breach cured
     let amount := match premium with
       | none => FactStatus.undetermined
       | some p => FactStatus.ofBool (decide (fine = p * 2))
     (hold.1, hold.2, scopedFact (owner.or manager) (hold.1.and amount))⟩

theorem insurance_cure_split (o m b c : FactStatus) (p : Option Nat) (f : Nat) :
    uninsured.expected o m b c p f =
      if o = .established ∨ m = .established then
        (b, b.and c.not, match p with
          | none => if b = .negated then .negated else .undetermined
          | some n => if f = n + n then b else .negated)
      else (.undetermined, .undetermined, .undetermined) := by
  simp only [uninsured, traffic_insurance_subject, scopedFact, FactStatus.or_eq_established_iff]
  split
  · cases p with
    | none => cases b <;> rfl
    | some n =>
      by_cases h : f = n + n <;> cases b <;> simp [Nat.mul_two, h, FactStatus.ofBool] <;> rfl
  · rfl

-- 若缺基数时直接沿用原违法状态，已补保和补保待核两种情形都会误判为仍有扣留依据。
example :
    let check := fun c => uninsured.expected .established .negated .established c none 190000
    check .established = (.established, .negated, .undetermined) ∧
    check .negated = (.established, .established, .undetermined) ∧
    check .undetermined = (.established, .undetermined, .undetermined) := by decide

/-- 第六项内部的两个要件。 -/
@[legal_model] def forcedPassage : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 99 "1.6"
       "（六）违反交通管制的规定强行通行，不听劝阻的；"
     methods := [.literal]
     conclusion := "违反管制强行通行还须不听劝阻。"
     scopeNote := "只核第六项。"
     externalFacts := ["违反管制强行通行、不听劝阻。"] },
   fun forced ignored => forced.and ignored⟩

/-- 两个独立输出分别检查罚款区间与可并处拘留的上限。日数为拟并处的正整数日。 -/
@[legal_model] def passageSanctions :
    LegalModel (FactStatus → FactStatus → Nat → Nat → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 99 "1"
       "有下列行为之一的，由公安机关交通管理部门处二百元以上二千元以下罚款："
     methods := [.literal]
     supporting := [
       ⟨forcedPassage.reading.source, .relatedProvision, "第六项的事实条件。"⟩,
       ⟨.inEdition ⟨"cn_04_044", "2021-04-29"⟩ 99 "2"
        "有第一项、第三项、第五项至第八项情形之一的，可以并处十五日以下拘留。",
        .relatedProvision, "第六项属于可以并处拘留的情形。"⟩]
     conclusion := "以上、以下均含本数。罚款与拘留分别核对，零日不表示一次拘留。"
     scopeNote := "仅核第六项，不决定是否并处，不由罚款机关推定拘留裁决权。"
     externalFacts := ["第六项事实、拟罚款（分）及拟拘留日数。"] },
   fun forced ignored fine days =>
     let t := forcedPassage.expected forced ignored
     (t.and (.ofBool (decide (20000 ≤ fine ∧ fine ≤ 200000))),
      t.and (.ofBool (decide (0 < days ∧ days ≤ 15))))⟩

theorem passage_elements (a b : FactStatus) :
    (forcedPassage.expected a b = .established ↔ a = .established ∧ b = .established) ∧
    (forcedPassage.expected a b = .negated ↔ a = .negated ∨ b = .negated) := by
  cases a <;> cases b <;> decide

theorem passage_fine_and_custody (a b : FactStatus) (f d : Nat) :
    passageSanctions.expected a b f d =
      (if 19999 < f ∧ f < 200001 then forcedPassage.expected a b else .negated,
       if d ≠ 0 ∧ d < 16 then forcedPassage.expected a b else .negated) := by
  simp only [passageSanctions]
  apply Prod.ext
  · by_cases h : 20000 ≤ f ∧ f ≤ 200000
    · simp [h, show 19999 < f ∧ f < 200001 by omega, FactStatus.ofBool, FactStatus.and_established]
    · simp [h, show ¬(19999 < f ∧ f < 200001) by omega, FactStatus.ofBool]
      cases forcedPassage.expected a b <;> rfl
  · by_cases h : 0 < d ∧ d ≤ 15
    · simp [h, show d ≠ 0 ∧ d < 16 by omega, FactStatus.ofBool, FactStatus.and_established]
    · simp [h, show ¬(d ≠ 0 ∧ d < 16) by omega, FactStatus.ofBool]
      cases forcedPassage.expected a b <;> rfl

@[legal_model, legal_non_action] inductive Payer where
  | pedestrian | passenger | nonMotorDriver
  deriving DecidableEq, Repr

@[legal_model] def payers : LegalModel (List Payer) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 108 "2" "行人、乘车人和非机动车驾驶人"
     methods := [.literal]
     conclusion := "按违法时的身份核对其中一类。"
     scopeNote := "仅列本款当场收缴对象。" },
   [.pedestrian, .passenger, .nonMotorDriver]⟩

@[legal_model] def payerTerms : LegalModel.EnumerationMapping payers :=
  { entries := [("行人", [.pedestrian]), ("乘车人", [.passenger]), ("非机动车驾驶人", [.nonMotorDriver])] }

@[legal_model] def spotCollection : LegalModel (Option Payer → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 108 "2"
       "对行人、乘车人和非机动车驾驶人的罚款，当事人无异议的，可以当场予以收缴罚款。"
     methods := [.literal]
     conclusion := "本款对象已核实且无异议才得出可当场收缴。"
     scopeNote := "已有罚款。其他身份或身份不清均不判断收缴权限，不推定已经缴款。"
     externalFacts := ["本款身份、是否提出异议。"] },
   fun payer objection => match payer with
     | none => .undetermined
     | some p => scopedFact (.ofBool (decide (p ∈ payers.expected))) objection.not⟩

theorem traffic_collection_objection (p : Option Payer) (o : FactStatus) :
    spotCollection.expected p o =
      if p = none then .undetermined else
      if o = .negated then .established else if o = .established then .negated else .undetermined := by
  cases p with
  | none => rfl
  | some p => cases p <;> cases o <;> decide

theorem decision_without_collection (p : Payer) (f : Nat) (h : 1 ≤ f ∧ f ≤ 20000) :
    spotFine.expected .established .established (some f) = .established ∧
    spotCollection.expected (some p) .established = .negated := by
  cases f with
  | zero => omega
  | succ n =>
    rw [traffic_spot_positive, traffic_collection_objection]
    simp [show n < 20000 by omega]

example : spotFine.expected .established .established (some 0) = .undetermined ∧
    spotFine.expected .established .established (some 1) = .established := by decide

/-- 在接受处理期限的观察时点，分别核逾期未处理与无正当理由的吊证条件。 -/
@[legal_model] def missedAppearance :
    LegalModel (Option Nat → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 110 "2"
       "道路交通违法行为人应当在十五日内到公安机关交通管理部门接受处理。无正当理由逾期未接受处理的，吊销机动车驾驶证。"
     methods := [.literal]
     conclusion := "十五日内含本数。逾期且仍未接受处理还要无正当理由才触发本句吊证条件。"
     scopeNote := "仅限本款应接受处理的违法行为人。不判断此前已经发生的逾期后果或实际吊证。"
     assumptions := ["日序由外部依起算、顺延及届满时刻核定，第十六日起表示已过期限。"]
     externalFacts := ["法定日序、截至观察时是否已到交管部门接受处理、有无正当理由。"] },
   fun day appeared excused =>
     let late := match day with
       | none => FactStatus.undetermined
       | some n => FactStatus.ofBool (decide (15 < n))
     let missed := late.and appeared.not
     (missed, missed.and excused.not)⟩

theorem appearance_limit_and_excuse (n : Nat) (a e : FactStatus) :
    missedAppearance.expected (some n) a e =
      if n ≤ 15 then (.negated, .negated) else (a.not, a.not.and e.not) := by
  by_cases h : n ≤ 15
  · simp [missedAppearance, h, Nat.not_lt.mpr h, FactStatus.ofBool]
    cases a <;> cases e <;> decide
  · simp [missedAppearance, h, Nat.lt_of_not_ge h, FactStatus.ofBool, FactStatus.established_and]

theorem appearance_clock_missing (a e : FactStatus) :
    missedAppearance.expected none a e =
      (if a = .established then .negated else .undetermined,
       if a = .established ∨ e = .established then .negated else .undetermined) := by
  cases a <;> cases e <;> decide

/-- 县、市公安局按共用后缀展开。 -/
@[legal_model, legal_non_action] inductive Decider where
  | countyBureau | cityBureau | branch | equivalent
  deriving DecidableEq, Repr

@[legal_model] def deciders : LegalModel (List Decider) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 111 "1"
       "县、市公安局、公安分局或者相当于县一级的公安机关"
     methods := [.literal]
     conclusion := "县、市分别修饰公安局，另列公安分局和相当于县一级的公安机关。"
     scopeNote := "只列本法拘留裁决机关类别。" },
   [.countyBureau, .cityBureau, .branch, .equivalent]⟩

@[legal_model] def deciderTerms : LegalModel.EnumerationMapping deciders :=
  { entries := [("县、市公安局", [.countyBureau, .cityBureau]), ("公安分局", [.branch]),
                ("相当于县一级的公安机关", [.equivalent])] }

/-- 前两项保留原罚款和拘留判断，第三项再核拘留裁决主体。 -/
@[legal_model] def custodyReview :
    LegalModel (FactStatus → FactStatus → Nat → Nat → Option Decider →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 111 "1"
       "对违反本法规定予以拘留的行政处罚，由县、市公安局、公安分局或者相当于县一级的公安机关裁决。"
     methods := [.literal, .systematic]
     supporting := [⟨passageSanctions.reading.source, .relatedProvision, "罚款区间。"⟩,
       ⟨forcedPassage.reading.source, .relatedProvision, "强行通行的事实基础。"⟩,
       ⟨.inEdition ⟨"cn_04_044", "2021-04-29"⟩ 99 "2"
        "有第一项、第三项、第五项至第八项情形之一的，可以并处十五日以下拘留。",
        .relatedProvision, "并处拘留的授权及上限。"⟩]
     conclusion := "并处条件不能代替裁决机关的身份核实。"
     scopeNote := "仅核第六项拘留路径，未核地域管辖及实际裁决。"
     externalFacts := ["第六项事实、拟罚款（分）、拟拘留日数、已核定的法定机关类别。其他或不明机关均不下裁决结论。"] },
   fun forced ignored fine days org =>
     let checks := passageSanctions.expected forced ignored fine days
     (checks.1, checks.2, match org with
       | none => .undetermined
       | some _ => checks.2)⟩

example (x : Decider) : x ∈ deciders.expected := by cases x <;> decide

theorem custody_authority_separate (a b : FactStatus) (f d : Nat) (o : Option Decider) :
    custodyReview.expected a b f d o =
      ((passageSanctions.expected a b f d).1, (passageSanctions.expected a b f d).2,
       if o = none then .undetermined else (passageSanctions.expected a b f d).2) := by
  cases o with
  | none => rfl
  | some _ => rfl

example : custodyReview.expected .established .established 20000 15 none =
    (.established, .established, .undetermined) := by decide

example : missedAppearance.expected (some 16) .negated .undetermined =
    (.established, .undetermined) := by decide

example : uninsured.expected .negated .negated .established .established (some 1) 2 =
    (.undetermined, .undetermined, .undetermined) := by decide

example : missedAppearance.expected (some 15) .negated .undetermined =
    (.negated, .negated) := by decide
example : custodyReview.expected .established .established 200000 16 (some .branch) =
    (.established, .negated, .negated) := by decide
example : custodyReview.expected .established .established 200001 15 (some .branch) =
    (.negated, .established, .established) := by decide

-- 按条款顺序固定每个主引及其辅助引文的位置。
example :
    [uninsured.reading, passageSanctions.reading, forcedPassage.reading,
     spotFine.reading, payers.reading,
     spotCollection.reading, missedAppearance.reading, deciders.reading, custodyReview.reading].map
      (fun r => ((r.source.provision.article, r.source.provision.paragraph),
        r.supporting.map (fun s => (s.source.provision.article, s.source.provision.paragraph)))) =
    [((98, "1"), []), ((99, "1"), [(99, "1.6"), (99, "2")]),
     ((99, "1.6"), []),
     ((107, "1"), []), ((108, "2"), []), ((108, "2"), []), ((110, "2"), []),
     ((111, "1"), []), ((111, "1"), [(99, "1"), (99, "1.6"), (99, "2")])] := by rfl

/-! ### 第98条　未投保扣车与罚款另核，已缴罚款须全额纳入救助基金，办法由国务院规定。
限前款实缴罚款与对应道路交通事故社会救助基金入账额（分）。差异提示核账，不推断资金去向。
以下枚举为核对问题。结果按款项顺序排列，未提供的事实保留待核。 -/

@[legal_model] structure InsuranceDispositionFacts where
  owner : FactStatus := .undetermined
  manager : FactStatus := .undetermined
  breach : FactStatus := .undetermined
  cured : FactStatus := .undetermined
  premium : Option Nat := none
  fine : Option Nat := none
  paidUnderArticle : FactStatus := .undetermined
  paid : Option Nat := none
  credited : Option Nat := none
  setsMeasures : FactStatus := .undetermined
  stateCouncil : FactStatus := .undetermined

@[legal_model, legal_non_action] inductive InsuranceDispositionPoint where
  | original
  | continuing
  | doubleFine
  | fundMismatch
  | wrongRuleMaker
  deriving DecidableEq, Repr

@[legal_model] def insuranceDispositionP1 : LegalModel (List InsuranceDispositionPoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 98) "1"
    "机动车所有人、管理人未按照国家规定投保机动车第三者责任强制保险的，由公安机关交通管理部门扣留车辆至依照规定投保后，并处依照规定投保最低责任限额应缴纳的保险费的二倍罚款。").literalModel
    "未投保扣车与罚款另核，已缴罚款须全额纳入救助基金，办法由国务院规定。" "第98条第1款，问题顺序对应下列结果。"
    [.original, .continuing, .doubleFine]

@[legal_model] def insuranceDispositionP1Terms : LegalModel.EnumerationMapping insuranceDispositionP1 :=
  insuranceDispositionP1.mapSingle
    "机动车所有人、管理人未按照国家规定投保机动车第三者责任强制保险的，由公安机关交通管理部门扣留车辆至依照规定投保后，并处依照规定投保最低责任限额应缴纳的保险费的二倍罚款。"

@[legal_model] def insuranceDispositionP2 : LegalModel (List InsuranceDispositionPoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 98) "2"
    "依照前款缴纳的罚款全部纳入道路交通事故社会救助基金。具体办法由国务院规定。").literalModel
    "未投保扣车与罚款另核，已缴罚款须全额纳入救助基金，办法由国务院规定。" "第98条第2款，问题顺序对应下列结果。"
    [.fundMismatch, .wrongRuleMaker]

@[legal_model] def insuranceDispositionP2Terms : LegalModel.EnumerationMapping insuranceDispositionP2 :=
  insuranceDispositionP2.mapSingle
    "依照前款缴纳的罚款全部纳入道路交通事故社会救助基金。具体办法由国务院规定。"

@[legal_model] def insuranceDisposition : LegalModel (InsuranceDispositionFacts → List FactStatus) :=
  ⟨{ source := insuranceDispositionP1.reading.source
     methods := [.literal]
     supporting := [⟨insuranceDispositionP2.reading.source, .relatedProvision, "同条配套条件及效果。"⟩]
     conclusion := "未投保扣车与罚款另核，已缴罚款须全额纳入救助基金，办法由国务院规定。"
     scopeNote := "限前款实缴罚款与对应道路交通事故社会救助基金入账额（分）。差异提示核账，不推断资金去向。" },
   fun x =>
     let hold := insuranceHold.expected x.owner x.manager x.breach x.cured
     let amount := match x.fine with
       | some f => (uninsured.expected x.owner x.manager x.breach x.cured x.premium f).2.2
       | none => FactStatus.undetermined
     let mismatch : FactStatus := match x.paid, x.credited with
       | some p, some c => .ofBool (decide (p ≠ c))
       | _, _ => .undetermined
     (insuranceDispositionP1.expected ++
      insuranceDispositionP2.expected).map fun
       | .original => hold.1
       | .continuing => hold.2
       | .doubleFine => amount
       | .fundMismatch => x.paidUnderArticle.and mismatch
       | .wrongRuleMaker => x.setsMeasures.and x.stateCouncil.not⟩

theorem insurance_disposition_results (x : InsuranceDispositionFacts) :
    insuranceDisposition.expected x =
      let hold := insuranceHold.expected x.owner x.manager x.breach x.cured
      let amount := match x.fine with
        | some f => (uninsured.expected x.owner x.manager x.breach x.cured x.premium f).2.2
        | none => FactStatus.undetermined
      let mismatch : FactStatus := match x.paid, x.credited with
        | some p, some c => .ofBool (decide (p ≠ c))
        | _, _ => .undetermined
      [hold.1,
       hold.2,
       amount,
       x.paidUnderArticle.and mismatch,
       x.setsMeasures.and x.stateCouncil.not] := by rfl

example : (insuranceDisposition.expected {paidUnderArticle := .established, paid := some 200, credited := some 199})[3]? =
    some .established := by decide
example : (insuranceDisposition.expected {paidUnderArticle := .established, paid := some 200, credited := some 200})[3]? =
    some .negated := by decide
example : (insuranceDisposition.expected {setsMeasures := .established, stateCouncil := .negated})[4]? =
    some .established := by decide
example : (insuranceDisposition.expected {setsMeasures := .established, stateCouncil := .established})[4]? =
    some .negated := by decide

example :
    [insuranceDispositionP1.reading,
     insuranceDispositionP2.reading].map
      (fun r => (r.source.provision.article, r.source.provision.paragraph)) =
    [(98, "1"), (98, "2")] := rfl

/-! ### 第99条　八项任一触发交管罚款，第二、四项可并吊证，其余六项可并拘留。
限同一行为人，交车须交由对方驾驶。第五项强迫指强迫违反道路交通安全法律、法规和安全驾驶要求驾驶。速度用同尺度整数，限速为正，超过按严格大于解释。分、日均含法定端点，不推定实际并处。
以下枚举为核对问题。结果按款项顺序排列，未提供的事实保留待核。 -/

@[legal_model] structure OffenceSanctionsFacts where
  driving : FactStatus := .undetermined
  neverLicensed : FactStatus := .undetermined
  revoked : FactStatus := .undetermined
  suspended : FactStatus := .undetermined
  handedOver : FactStatus := .undetermined
  recipientUnlicensed : FactStatus := .undetermined
  recipientRevoked : FactStatus := .undetermined
  recipientSuspended : FactStatus := .undetermined
  causedCrash : FactStatus := .undetermined
  fled : FactStatus := .undetermined
  escapeCrime : FactStatus := .undetermined
  speed : Option Nat := none
  limit : Option Nat := none
  coercedDriver : FactStatus := .undetermined
  violatesSafetyRules : FactStatus := .undetermined
  resultingCrash : FactStatus := .undetermined
  coercionCrime : FactStatus := .undetermined
  forced : FactStatus := .undetermined
  ignored : FactStatus := .undetermined
  intentional : FactStatus := .undetermined
  damaged : FactStatus := .undetermined
  moved : FactStatus := .undetermined
  altered : FactStatus := .undetermined
  harm : FactStatus := .undetermined
  facilityCrime : FactStatus := .undetermined
  illegal : FactStatus := .undetermined
  intercepted : FactStatus := .undetermined
  detained : FactStatus := .undetermined
  ignoredAdvice : FactStatus := .undetermined
  seriousBlock : FactStatus := .undetermined
  substantialLoss : FactStatus := .undetermined
  fine : Option Nat := none
  days : Option Nat := none

@[legal_model, legal_non_action] inductive OffenceSanctionsPoint where
  | fineDue
  | fineInRange
  | drivingWithoutLicence
  | handover
  | escape
  | speeding
  | coercion
  | forcedPassage
  | facilities
  | obstruction
  | revocationAllowed
  | detentionAllowed
  | detentionInRange
  deriving DecidableEq, Repr

@[legal_model] def offenceSanctionsP1 : LegalModel (List OffenceSanctionsPoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 99) "1"
    "有下列行为之一的，由公安机关交通管理部门处二百元以上二千元以下罚款：").literalModel
    "八项任一触发交管罚款，第二、四项可并吊证，其余六项可并拘留。" "第99条第1款，问题顺序对应下列结果。"
    [.fineDue, .fineInRange]

@[legal_model] def offenceSanctionsP1Terms : LegalModel.EnumerationMapping offenceSanctionsP1 :=
  offenceSanctionsP1.mapSingle
    "有下列行为之一的，由公安机关交通管理部门处二百元以上二千元以下罚款："

@[legal_model] def offenceSanctionsP1Item1 : LegalModel (List OffenceSanctionsPoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 99) "1.1"
    "（一）未取得机动车驾驶证、机动车驾驶证被吊销或者机动车驾驶证被暂扣期间驾驶机动车的；").literalModel
    "八项任一触发交管罚款，第二、四项可并吊证，其余六项可并拘留。" "第99条第1款第1项，问题顺序对应下列结果。"
    [.drivingWithoutLicence]

@[legal_model] def offenceSanctionsP1Item1Terms : LegalModel.EnumerationMapping offenceSanctionsP1Item1 :=
  offenceSanctionsP1Item1.mapSingle
    "（一）未取得机动车驾驶证、机动车驾驶证被吊销或者机动车驾驶证被暂扣期间驾驶机动车的；"

@[legal_model] def offenceSanctionsP1Item2 : LegalModel (List OffenceSanctionsPoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 99) "1.2"
    "（二）将机动车交由未取得机动车驾驶证或者机动车驾驶证被吊销、暂扣的人驾驶的；").literalModel
    "八项任一触发交管罚款，第二、四项可并吊证，其余六项可并拘留。" "第99条第1款第2项，问题顺序对应下列结果。"
    [.handover]

@[legal_model] def offenceSanctionsP1Item2Terms : LegalModel.EnumerationMapping offenceSanctionsP1Item2 :=
  offenceSanctionsP1Item2.mapSingle
    "（二）将机动车交由未取得机动车驾驶证或者机动车驾驶证被吊销、暂扣的人驾驶的；"

@[legal_model] def offenceSanctionsP1Item3 : LegalModel (List OffenceSanctionsPoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 99) "1.3"
    "（三）造成交通事故后逃逸，尚不构成犯罪的；").literalModel
    "八项任一触发交管罚款，第二、四项可并吊证，其余六项可并拘留。" "第99条第1款第3项，问题顺序对应下列结果。"
    [.escape]

@[legal_model] def offenceSanctionsP1Item3Terms : LegalModel.EnumerationMapping offenceSanctionsP1Item3 :=
  offenceSanctionsP1Item3.mapSingle
    "（三）造成交通事故后逃逸，尚不构成犯罪的；"

@[legal_model] def offenceSanctionsP1Item4 : LegalModel (List OffenceSanctionsPoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 99) "1.4"
    "（四）机动车行驶超过规定时速百分之五十的；").literalModel
    "八项任一触发交管罚款，第二、四项可并吊证，其余六项可并拘留。" "第99条第1款第4项，问题顺序对应下列结果。"
    [.speeding]

@[legal_model] def offenceSanctionsP1Item4Terms : LegalModel.EnumerationMapping offenceSanctionsP1Item4 :=
  offenceSanctionsP1Item4.mapSingle
    "（四）机动车行驶超过规定时速百分之五十的；"

@[legal_model] def offenceSanctionsP1Item5 : LegalModel (List OffenceSanctionsPoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 99) "1.5"
    "（五）强迫机动车驾驶人违反道路交通安全法律、法规和机动车安全驾驶要求驾驶机动车，造成交通事故，尚不构成犯罪的；").literalModel
    "八项任一触发交管罚款，第二、四项可并吊证，其余六项可并拘留。" "第99条第1款第5项，问题顺序对应下列结果。"
    [.coercion]

@[legal_model] def offenceSanctionsP1Item5Terms : LegalModel.EnumerationMapping offenceSanctionsP1Item5 :=
  offenceSanctionsP1Item5.mapSingle
    "（五）强迫机动车驾驶人违反道路交通安全法律、法规和机动车安全驾驶要求驾驶机动车，造成交通事故，尚不构成犯罪的；"

@[legal_model] def offenceSanctionsP1Item6 : LegalModel (List OffenceSanctionsPoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 99) "1.6"
    "（六）违反交通管制的规定强行通行，不听劝阻的；").literalModel
    "八项任一触发交管罚款，第二、四项可并吊证，其余六项可并拘留。" "第99条第1款第6项，问题顺序对应下列结果。"
    [.forcedPassage]

@[legal_model] def offenceSanctionsP1Item6Terms : LegalModel.EnumerationMapping offenceSanctionsP1Item6 :=
  offenceSanctionsP1Item6.mapSingle
    "（六）违反交通管制的规定强行通行，不听劝阻的；"

@[legal_model] def offenceSanctionsP1Item7 : LegalModel (List OffenceSanctionsPoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 99) "1.7"
    "（七）故意损毁、移动、涂改交通设施，造成危害后果，尚不构成犯罪的；").literalModel
    "八项任一触发交管罚款，第二、四项可并吊证，其余六项可并拘留。" "第99条第1款第7项，问题顺序对应下列结果。"
    [.facilities]

@[legal_model] def offenceSanctionsP1Item7Terms : LegalModel.EnumerationMapping offenceSanctionsP1Item7 :=
  offenceSanctionsP1Item7.mapSingle
    "（七）故意损毁、移动、涂改交通设施，造成危害后果，尚不构成犯罪的；"

@[legal_model] def offenceSanctionsP1Item8 : LegalModel (List OffenceSanctionsPoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 99) "1.8"
    "（八）非法拦截、扣留机动车辆，不听劝阻，造成交通严重阻塞或者较大财产损失的。").literalModel
    "八项任一触发交管罚款，第二、四项可并吊证，其余六项可并拘留。" "第99条第1款第8项，问题顺序对应下列结果。"
    [.obstruction]

@[legal_model] def offenceSanctionsP1Item8Terms : LegalModel.EnumerationMapping offenceSanctionsP1Item8 :=
  offenceSanctionsP1Item8.mapSingle
    "（八）非法拦截、扣留机动车辆，不听劝阻，造成交通严重阻塞或者较大财产损失的。"

@[legal_model] def offenceSanctionsP2 : LegalModel (List OffenceSanctionsPoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 99) "2"
    "行为人有前款第二项、第四项情形之一的，可以并处吊销机动车驾驶证；有第一项、第三项、第五项至第八项情形之一的，可以并处十五日以下拘留。").literalModel
    "八项任一触发交管罚款，第二、四项可并吊证，其余六项可并拘留。" "第99条第2款，问题顺序对应下列结果。"
    [.revocationAllowed, .detentionAllowed, .detentionInRange]

@[legal_model] def offenceSanctionsP2Terms : LegalModel.EnumerationMapping offenceSanctionsP2 :=
  offenceSanctionsP2.mapSingle
    "行为人有前款第二项、第四项情形之一的，可以并处吊销机动车驾驶证；有第一项、第三项、第五项至第八项情形之一的，可以并处十五日以下拘留。"

@[legal_model] def offenceSanctions : LegalModel (OffenceSanctionsFacts → List FactStatus) :=
  ⟨{ source := offenceSanctionsP1.reading.source
     methods := [.literal]
     supporting := [⟨offenceSanctionsP1Item1.reading.source, .relatedProvision, "同条配套条件及效果。"⟩,
       ⟨offenceSanctionsP1Item2.reading.source, .relatedProvision, "同条配套条件及效果。"⟩,
       ⟨offenceSanctionsP1Item3.reading.source, .relatedProvision, "同条配套条件及效果。"⟩,
       ⟨offenceSanctionsP1Item4.reading.source, .relatedProvision, "同条配套条件及效果。"⟩,
       ⟨offenceSanctionsP1Item5.reading.source, .relatedProvision, "同条配套条件及效果。"⟩,
       ⟨offenceSanctionsP1Item6.reading.source, .relatedProvision, "同条配套条件及效果。"⟩,
       ⟨offenceSanctionsP1Item7.reading.source, .relatedProvision, "同条配套条件及效果。"⟩,
       ⟨offenceSanctionsP1Item8.reading.source, .relatedProvision, "同条配套条件及效果。"⟩,
       ⟨offenceSanctionsP2.reading.source, .relatedProvision, "同条配套条件及效果。"⟩]
     conclusion := "八项任一触发交管罚款，第二、四项可并吊证，其余六项可并拘留。"
     scopeNote := "限同一行为人，交车须交由对方驾驶。第五项强迫指强迫违反道路交通安全法律、法规和安全驾驶要求驾驶。速度用同尺度整数，限速为正，超过按严格大于解释。分、日均含法定端点，不推定实际并处。" },
   fun x =>
     let first := x.driving.and (x.neverLicensed.or (x.revoked.or x.suspended))
     let second := x.handedOver.and
       (x.recipientUnlicensed.or (x.recipientRevoked.or x.recipientSuspended))
     let third := (x.causedCrash.and x.fled).and x.escapeCrime.not
     let fourth : FactStatus := match x.speed, x.limit with
       | some v, some (l + 1) => .ofBool (decide (3 * (l + 1) < 2 * v))
       | _, _ => .undetermined
     let fifth := ((x.coercedDriver.and x.violatesSafetyRules).and x.resultingCrash).and x.coercionCrime.not
     let sixth := forcedPassage.expected x.forced x.ignored
     let seventh := (x.intentional.and (x.damaged.or (x.moved.or x.altered))).and
       (x.harm.and x.facilityCrime.not)
     let eighth := (x.illegal.and (x.intercepted.or x.detained)).and
       (x.ignoredAdvice.and (x.seriousBlock.or x.substantialLoss))
     let revoke := second.or fourth
     let custody := (first.or third).or ((fifth.or sixth).or (seventh.or eighth))
     let anyOffence := revoke.or custody
     let fineOK : FactStatus := match x.fine with
       | some f => .ofBool (decide (20000 ≤ f ∧ f ≤ 200000))
       | none => .undetermined
     let daysOK : FactStatus := match x.days with
       | some d => .ofBool (decide (0 < d ∧ d ≤ 15))
       | none => .undetermined
     (offenceSanctionsP1.expected ++
      offenceSanctionsP1Item1.expected ++
      offenceSanctionsP1Item2.expected ++
      offenceSanctionsP1Item3.expected ++
      offenceSanctionsP1Item4.expected ++
      offenceSanctionsP1Item5.expected ++
      offenceSanctionsP1Item6.expected ++
      offenceSanctionsP1Item7.expected ++
      offenceSanctionsP1Item8.expected ++
      offenceSanctionsP2.expected).map fun
       | .fineDue => anyOffence
       | .fineInRange => anyOffence.and fineOK
       | .drivingWithoutLicence => first
       | .handover => second
       | .escape => third
       | .speeding => fourth
       | .coercion => fifth
       | .forcedPassage => sixth
       | .facilities => seventh
       | .obstruction => eighth
       | .revocationAllowed => revoke
       | .detentionAllowed => custody
       | .detentionInRange => custody.and daysOK⟩

theorem offence_sanctions_results (x : OffenceSanctionsFacts) :
    offenceSanctions.expected x =
      let first := x.driving.and (x.neverLicensed.or (x.revoked.or x.suspended))
      let second := x.handedOver.and
        (x.recipientUnlicensed.or (x.recipientRevoked.or x.recipientSuspended))
      let third := (x.causedCrash.and x.fled).and x.escapeCrime.not
      let fourth : FactStatus := match x.speed, x.limit with
        | some v, some (l + 1) => .ofBool (decide (3 * (l + 1) < 2 * v))
        | _, _ => .undetermined
      let fifth := ((x.coercedDriver.and x.violatesSafetyRules).and x.resultingCrash).and x.coercionCrime.not
      let sixth := forcedPassage.expected x.forced x.ignored
      let seventh := (x.intentional.and (x.damaged.or (x.moved.or x.altered))).and
        (x.harm.and x.facilityCrime.not)
      let eighth := (x.illegal.and (x.intercepted.or x.detained)).and
        (x.ignoredAdvice.and (x.seriousBlock.or x.substantialLoss))
      let revoke := second.or fourth
      let custody := (first.or third).or ((fifth.or sixth).or (seventh.or eighth))
      let anyOffence := revoke.or custody
      let fineOK : FactStatus := match x.fine with
        | some f => .ofBool (decide (20000 ≤ f ∧ f ≤ 200000))
        | none => .undetermined
      let daysOK : FactStatus := match x.days with
        | some d => .ofBool (decide (0 < d ∧ d ≤ 15))
        | none => .undetermined
      [anyOffence,
       anyOffence.and fineOK,
       first,
       second,
       third,
       fourth,
       fifth,
       sixth,
       seventh,
       eighth,
       revoke,
       custody,
       custody.and daysOK] := by rfl

example : (offenceSanctions.expected {driving := .established, suspended := .established, fine := some 19999})[1]? =
    some .negated := by decide
example : (offenceSanctions.expected {driving := .established, suspended := .established, fine := some 20000})[1]? =
    some .established := by decide
example : (offenceSanctions.expected {handedOver := .established, recipientRevoked := .established})[10]? =
    some .established := by decide
example : (offenceSanctions.expected {causedCrash := .established, fled := .established, escapeCrime := .established})[4]? =
    some .negated := by decide
example : (offenceSanctions.expected {causedCrash := .established, fled := .established, escapeCrime := .negated})[4]? =
    some .established := by decide
example : (offenceSanctions.expected {limit := some 60, speed := some 90})[5]? =
    some .negated := by decide
example : (offenceSanctions.expected {limit := some 60, speed := some 91})[5]? =
    some .established := by decide
example : (offenceSanctions.expected {limit := some 0, speed := some 91})[5]? =
    some .undetermined := by decide
example : (offenceSanctions.expected {
    coercedDriver := .established,
    violatesSafetyRules := .established,
    resultingCrash := .negated,
    coercionCrime := .negated})[6]? =
    some .negated := by decide
example : (offenceSanctions.expected {
    coercedDriver := .established,
    violatesSafetyRules := .established,
    resultingCrash := .established,
    coercionCrime := .negated})[6]? =
    some .established := by decide
example : (offenceSanctions.expected {
    intentional := .established,
    moved := .established,
    harm := .established,
    facilityCrime := .negated})[8]? =
    some .established := by decide
example : (offenceSanctions.expected {
    intentional := .established,
    moved := .established,
    harm := .negated,
    facilityCrime := .negated})[8]? =
    some .negated := by decide
example : (offenceSanctions.expected {
    illegal := .established,
    intercepted := .established,
    ignoredAdvice := .established,
    substantialLoss := .established})[9]? =
    some .established := by decide
example : (offenceSanctions.expected {
    illegal := .established,
    intercepted := .established,
    ignoredAdvice := .negated,
    substantialLoss := .established})[9]? =
    some .negated := by decide
example : (offenceSanctions.expected {forced := .established, ignored := .established, days := some 15})[12]? =
    some .established := by decide
example : (offenceSanctions.expected {forced := .established, ignored := .established, days := some 16})[12]? =
    some .negated := by decide

example :
    [offenceSanctionsP1.reading,
     offenceSanctionsP1Item1.reading,
     offenceSanctionsP1Item2.reading,
     offenceSanctionsP1Item3.reading,
     offenceSanctionsP1Item4.reading,
     offenceSanctionsP1Item5.reading,
     offenceSanctionsP1Item6.reading,
     offenceSanctionsP1Item7.reading,
     offenceSanctionsP1Item8.reading,
     offenceSanctionsP2.reading].map
      (fun r => (r.source.provision.article, r.source.provision.paragraph)) =
    [(99, "1"), (99, "1.1"), (99, "1.2"), (99, "1.3"), (99, "1.4"), (99, "1.5"), (99, "1.6"), (99, "1.7"), (99, "1.8"), (99, "2")] := rfl

/-! ### 第108条　分别核指定银行按期缴款、逾期未依第一款缴款、现场收缴、统一收据和拒缴权。
自收到决定书起分别记实际缴款和核查的法定日序，第15日仍在期内。已缴按缴款日核指定银行履行，未缴按核查日核逾期。缴款不明或缺日数时能排除逾期则排除，否则待核。第二款对象无异议且确已当场收缴时排除银行逾期，许可本身不等于实收。统一收据须由省、自治区或直辖市财政部门统一制发并出具。
以下枚举为核对问题。结果按款项顺序排列，未提供的事实保留待核。 -/

@[legal_model] structure PaymentProcedureFacts where
  received : FactStatus := .undetermined
  paymentDay : Option Nat := none
  checkDay : Option Nat := none
  designatedBank : FactStatus := .undetermined
  paid : FactStatus := .undetermined
  payer : Option Payer := none
  objection : FactStatus := .undetermined
  /-- 已实际当场收缴。collection 只表示进入收缴场景，供第三款核对。 -/
  collectedOnSite : FactStatus := .undetermined
  collection : FactStatus := .undetermined
  issued : FactStatus := .undetermined
  provincialFinance : FactStatus := .undetermined
  uniform : FactStatus := .undetermined

@[legal_model, legal_non_action] inductive PaymentProcedurePoint where
  | bankPaidInTime
  | bankOverdue
  | onSite
  | receiptGap
  | refusal
  deriving DecidableEq, Repr

@[legal_model] def paymentProcedureP1 : LegalModel (List PaymentProcedurePoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 108) "1"
    "当事人应当自收到罚款的行政处罚决定书之日起十五日内，到指定的银行缴纳罚款。").literalModel
    "分别核指定银行按期缴款、逾期未依第一款缴款、现场收缴、统一收据和拒缴权。" "第108条第1款，问题顺序对应下列结果。"
    [.bankPaidInTime, .bankOverdue]

@[legal_model] def paymentProcedureP1Terms : LegalModel.EnumerationMapping paymentProcedureP1 :=
  paymentProcedureP1.mapSingle
    "当事人应当自收到罚款的行政处罚决定书之日起十五日内，到指定的银行缴纳罚款。"

@[legal_model] def paymentProcedureP2 : LegalModel (List PaymentProcedurePoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 108) "2"
    "对行人、乘车人和非机动车驾驶人的罚款，当事人无异议的，可以当场予以收缴罚款。").literalModel
    "分别核指定银行按期缴款、逾期未依第一款缴款、现场收缴、统一收据和拒缴权。" "第108条第2款，问题顺序对应下列结果。"
    [.onSite]

@[legal_model] def paymentProcedureP2Terms : LegalModel.EnumerationMapping paymentProcedureP2 :=
  paymentProcedureP2.mapSingle
    "对行人、乘车人和非机动车驾驶人的罚款，当事人无异议的，可以当场予以收缴罚款。"

@[legal_model] def paymentProcedureP3 : LegalModel (List PaymentProcedurePoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 108) "3"
    "罚款应当开具省、自治区、直辖市财政部门统一制发的罚款收据；不出具财政部门统一制发的罚款收据的，当事人有权拒绝缴纳罚款。").literalModel
    "分别核指定银行按期缴款、逾期未依第一款缴款、现场收缴、统一收据和拒缴权。" "第108条第3款，问题顺序对应下列结果。"
    [.receiptGap, .refusal]

@[legal_model] def paymentProcedureP3Terms : LegalModel.EnumerationMapping paymentProcedureP3 :=
  paymentProcedureP3.mapSingle
    "罚款应当开具省、自治区、直辖市财政部门统一制发的罚款收据；不出具财政部门统一制发的罚款收据的，当事人有权拒绝缴纳罚款。"

@[legal_model] def paymentProcedure : LegalModel (PaymentProcedureFacts → List FactStatus) :=
  ⟨{ source := paymentProcedureP1.reading.source
     methods := [.literal]
     supporting := [⟨paymentProcedureP2.reading.source, .relatedProvision, "同条配套条件及效果。"⟩,
       ⟨paymentProcedureP3.reading.source, .relatedProvision, "同条配套条件及效果。"⟩]
     conclusion := "分别核指定银行按期缴款、逾期未依第一款缴款、现场收缴、统一收据和拒缴权。"
     scopeNote := "自收到决定书起分别记实际缴款和核查的法定日序，第15日仍在期内。已缴按缴款日核指定银行履行，未缴按核查日核逾期。缴款不明或缺日数时能排除逾期则排除，否则待核。第二款对象无异议且确已当场收缴时排除银行逾期，许可本身不等于实收。统一收据须由省、自治区或直辖市财政部门统一制发并出具。" },
   fun x =>
     let spot := spotCollection.expected x.payer x.objection
     let collected := spot.and x.collectedOnSite
     let afterLimit : FactStatus := match x.checkDay with
       | some d => .ofBool (decide (15 < d))
       | none => .undetermined
     let timely : FactStatus := match x.paymentDay with
       | some d => .ofBool (decide (d ≤ 15))
       | none => afterLimit.not.or .undetermined
     let bank := if collected = .established then FactStatus.negated else x.designatedBank.and timely
     let overdue : FactStatus := match collected, x.paid with
       | .established, _ => .negated
       | _, .established => (x.designatedBank.or collected.not).and (timely.not.or (afterLimit.and bank.not))
       | _, .negated => afterLimit
       | _, .undetermined => afterLimit.and .undetermined
     let valid := x.issued.and (x.provincialFinance.and x.uniform)
     (paymentProcedureP1.expected ++
      paymentProcedureP2.expected ++
      paymentProcedureP3.expected).map fun
       | .bankPaidInTime => x.received.and (x.paid.and bank)
       | .bankOverdue => x.received.and overdue
       | .onSite => spot
       | .receiptGap => x.collection.and valid.not
       | .refusal => receiptRefusal.expected x.collection valid⟩

theorem payment_procedure_results (x : PaymentProcedureFacts) :
    paymentProcedure.expected x =
      let spot := spotCollection.expected x.payer x.objection
      let collected := spot.and x.collectedOnSite
      let afterLimit : FactStatus := match x.checkDay with
        | some d => .ofBool (decide (15 < d))
        | none => .undetermined
      let timely : FactStatus := match x.paymentDay with
        | some d => .ofBool (decide (d ≤ 15))
        | none => afterLimit.not.or .undetermined
      let bank := if collected = .established then FactStatus.negated else x.designatedBank.and timely
      let overdue : FactStatus := match collected, x.paid with
        | .established, _ => .negated
        | _, .established => (x.designatedBank.or collected.not).and (timely.not.or (afterLimit.and bank.not))
        | _, .negated => afterLimit
        | _, .undetermined => afterLimit.and .undetermined
      let valid := x.issued.and (x.provincialFinance.and x.uniform)
      [x.received.and (x.paid.and bank),
       x.received.and overdue,
       spot,
       x.collection.and valid.not,
       receiptRefusal.expected x.collection valid] := by rfl

theorem unpaid_before_deadline (x : PaymentProcedureFacts) (d : Nat) (h : d ≤ 15) :
    (paymentProcedure.expected {x with paid := .negated, checkDay := some d}).take 2 =
      [.negated, .negated] := by
  rw [payment_procedure_results]
  have hn : ¬ 15 < d := Nat.not_lt.mpr h
  simp [hn, FactStatus.ofBool]
  cases x.received <;> cases (spotCollection.expected x.payer x.objection).and x.collectedOnSite <;>
    constructor <;> rfl

example : (paymentProcedure.expected {
    received := .established,
    paid := .negated, checkDay := some 3}).take 2 =
    [.negated, .negated] := by decide
example : (paymentProcedure.expected {
    received := .established,
    paid := .negated, checkDay := some 15}).take 2 =
    [.negated, .negated] := by decide
example : (paymentProcedure.expected {
    received := .established,
    paid := .negated, checkDay := some 16}).take 2 =
    [.negated, .established] := by decide
example : (paymentProcedure.expected {
    received := .established,
    paid := .negated}).take 2 =
    [.negated, .undetermined] := by decide
example : (paymentProcedure.expected {
    received := .established,
    paid := .undetermined, checkDay := some 15}).take 2 =
    [.undetermined, .negated] := by decide
example : (paymentProcedure.expected {
    received := .established,
    paid := .undetermined, checkDay := some 16}).take 2 =
    [.undetermined, .undetermined] := by decide
example : (paymentProcedure.expected {
    received := .established,
    paid := .established, designatedBank := .established, paymentDay := some 15}).take 2 =
    [.established, .negated] := by decide
example : (paymentProcedure.expected {
    received := .established,
    paid := .established, designatedBank := .established, paymentDay := some 16}).take 2 =
    [.negated, .established] := by decide
example : (paymentProcedure.expected {
    received := .established,
    paid := .established, designatedBank := .established}).take 2 =
    [.undetermined, .undetermined] := by decide
example : (paymentProcedure.expected {
    received := .established,
    paid := .established, designatedBank := .negated, paymentDay := some 15, checkDay := some 15}).take 2 =
    [.negated, .negated] := by decide
example : (paymentProcedure.expected {
    received := .established,
    payer := some .pedestrian, objection := .negated, collectedOnSite := .established,
    paid := .established, designatedBank := .negated, checkDay := some 16}).take 2 =
    [.negated, .negated] := by decide
example : (paymentProcedure.expected {
    received := .established,
    payer := some .pedestrian, objection := .negated, paid := .negated, checkDay := some 16}).take 2 =
    [.negated, .established] := by decide
example : (paymentProcedure.expected {
    received := .established, paid := .established, designatedBank := .negated,
    collectedOnSite := .negated, paymentDay := some 15, checkDay := some 16}).take 2 =
    [.negated, .established] := by decide
example : (paymentProcedure.expected {
    received := .established, paid := .established, designatedBank := .established,
    checkDay := some 15}).take 2 = [.established, .negated] := by decide
example : (paymentProcedure.expected {
    collection := .established,
    issued := .established,
    provincialFinance := .negated,
    uniform := .established})[4]? =
    some .established := by decide
example : (paymentProcedure.expected {
    collection := .established,
    issued := .established,
    provincialFinance := .established,
    uniform := .established})[4]? =
    some .negated := by decide

example :
    [paymentProcedureP1.reading,
     paymentProcedureP2.reading,
     paymentProcedureP3.reading].map
      (fun r => (r.source.provision.article, r.source.provision.paragraph)) =
    [(108, "1"), (108, "2"), (108, "3")] := rfl

/-! ### 第110条　先扣证后须在二十四小时内移交，另核十五日处理及暂扣吊销的决定书。
对象为道路交通违法行为人。执勤交警认为应暂扣或吊销时可先扣证，移交义务自依本款扣证时发生。已移交按扣证至移交交管部门的用时，未移交按扣证至核查的用时，分钟零头向上取整。核查时未超过1440分钟可排除缺口，超过后移交不明或缺移交用时仍待核。先扣不是暂扣处罚。
以下枚举为核对问题。结果按款项顺序排列，未提供的事实保留待核。 -/

@[legal_model] structure LicenceProcedureFacts where
  onDutyOfficer : FactStatus := .undetermined
  considersSuspension : FactStatus := .undetermined
  considersRevocation : FactStatus := .undetermined
  seized : FactStatus := .undetermined
  transferredToAuthority : FactStatus := .undetermined
  transferMinutes : Option Nat := none
  elapsedMinutes : Option Nat := none
  day : Option Nat := none
  appeared : FactStatus := .undetermined
  excused : FactStatus := .undetermined
  trafficAuthority : FactStatus := .undetermined
  suspended : FactStatus := .undetermined
  revoked : FactStatus := .undetermined
  issuedDecision : FactStatus := .undetermined

@[legal_model, legal_non_action] inductive LicenceProcedurePoint where
  | maySeize
  | transferDue
  | transferGap
  | overdue
  | revokeForAbsence
  | decisionDue
  | missingDecision
  deriving DecidableEq, Repr

@[legal_model] def licenceProcedureP1 : LegalModel (List LicenceProcedurePoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 110) "1"
    "执行职务的交通警察认为应当对道路交通违法行为人给予暂扣或者吊销机动车驾驶证处罚的，可以先予扣留机动车驾驶证，并在二十四小时内将案件移交公安机关交通管理部门处理。").literalModel
    "先扣证后须在二十四小时内移交，另核十五日处理及暂扣吊销的决定书。" "第110条第1款，问题顺序对应下列结果。"
    [.maySeize, .transferDue, .transferGap]

@[legal_model] def licenceProcedureP1Terms : LegalModel.EnumerationMapping licenceProcedureP1 :=
  licenceProcedureP1.mapSingle
    "执行职务的交通警察认为应当对道路交通违法行为人给予暂扣或者吊销机动车驾驶证处罚的，可以先予扣留机动车驾驶证，并在二十四小时内将案件移交公安机关交通管理部门处理。"

@[legal_model] def licenceProcedureP2 : LegalModel (List LicenceProcedurePoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 110) "2"
    "道路交通违法行为人应当在十五日内到公安机关交通管理部门接受处理。无正当理由逾期未接受处理的，吊销机动车驾驶证。").literalModel
    "先扣证后须在二十四小时内移交，另核十五日处理及暂扣吊销的决定书。" "第110条第2款，问题顺序对应下列结果。"
    [.overdue, .revokeForAbsence]

@[legal_model] def licenceProcedureP2Terms : LegalModel.EnumerationMapping licenceProcedureP2 :=
  licenceProcedureP2.mapSingle
    "道路交通违法行为人应当在十五日内到公安机关交通管理部门接受处理。无正当理由逾期未接受处理的，吊销机动车驾驶证。"

@[legal_model] def licenceProcedureP3 : LegalModel (List LicenceProcedurePoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 110) "3"
    "公安机关交通管理部门暂扣或者吊销机动车驾驶证的，应当出具行政处罚决定书。").literalModel
    "先扣证后须在二十四小时内移交，另核十五日处理及暂扣吊销的决定书。" "第110条第3款，问题顺序对应下列结果。"
    [.decisionDue, .missingDecision]

@[legal_model] def licenceProcedureP3Terms : LegalModel.EnumerationMapping licenceProcedureP3 :=
  licenceProcedureP3.mapSingle
    "公安机关交通管理部门暂扣或者吊销机动车驾驶证的，应当出具行政处罚决定书。"

@[legal_model] def licenceProcedure : LegalModel (LicenceProcedureFacts → List FactStatus) :=
  ⟨{ source := licenceProcedureP1.reading.source
     methods := [.literal]
     supporting := [⟨licenceProcedureP2.reading.source, .relatedProvision, "同条配套条件及效果。"⟩,
       ⟨licenceProcedureP3.reading.source, .relatedProvision, "同条配套条件及效果。"⟩]
     conclusion := "先扣证后须在二十四小时内移交，另核十五日处理及暂扣吊销的决定书。"
     scopeNote := "对象为道路交通违法行为人。执勤交警认为应暂扣或吊销时可先扣证，移交义务自依本款扣证时发生。已移交按扣证至移交交管部门的用时，未移交按扣证至核查的用时，分钟零头向上取整。核查时未超过1440分钟可排除缺口，超过后移交不明或缺移交用时仍待核。先扣不是暂扣处罚。" },
   fun x =>
     let permission := x.onDutyOfficer.and (x.considersSuspension.or x.considersRevocation)
     let expired : FactStatus := match x.elapsedMinutes with
       | some m => .ofBool (decide (1440 < m))
       | none => .undetermined
     let gap : FactStatus := match x.transferredToAuthority with
       | .established => match x.transferMinutes with
         | some m => .ofBool (decide (1440 < m))
         | none => expired.and .undetermined
       | .negated => expired
       | .undetermined => expired.and .undetermined
     let appearance := missedAppearance.expected x.day x.appeared x.excused
     let decision := x.trafficAuthority.and (x.suspended.or x.revoked)
     (licenceProcedureP1.expected ++
      licenceProcedureP2.expected ++
      licenceProcedureP3.expected).map fun
       | .maySeize => permission
       | .transferDue => x.seized.and permission
       | .transferGap => (x.seized.and permission).and gap
       | .overdue => appearance.1
       | .revokeForAbsence => appearance.2
       | .decisionDue => decision
       | .missingDecision => decision.and x.issuedDecision.not⟩

theorem licence_procedure_results (x : LicenceProcedureFacts) :
    licenceProcedure.expected x =
      let permission := x.onDutyOfficer.and (x.considersSuspension.or x.considersRevocation)
      let expired : FactStatus := match x.elapsedMinutes with
        | some m => .ofBool (decide (1440 < m))
        | none => .undetermined
      let gap : FactStatus := match x.transferredToAuthority with
        | .established => match x.transferMinutes with
          | some m => .ofBool (decide (1440 < m))
          | none => expired.and .undetermined
        | .negated => expired
        | .undetermined => expired.and .undetermined
      let appearance := missedAppearance.expected x.day x.appeared x.excused
      let decision := x.trafficAuthority.and (x.suspended.or x.revoked)
      [permission,
       x.seized.and permission,
       (x.seized.and permission).and gap,
       appearance.1,
       appearance.2,
       decision,
       decision.and x.issuedDecision.not] := by rfl

theorem untransferred_before_deadline (x : LicenceProcedureFacts) (m : Nat) (h : m ≤ 1440) :
    (licenceProcedure.expected {x with transferredToAuthority := .negated, elapsedMinutes := some m})[2]? =
      some .negated := by
  rw [licence_procedure_results]
  have hn : ¬ 1440 < m := Nat.not_lt.mpr h
  simp [hn, FactStatus.ofBool]
  cases x.seized.and (x.onDutyOfficer.and (x.considersSuspension.or x.considersRevocation)) <;> rfl

example : (licenceProcedure.expected {
    onDutyOfficer := .established, considersRevocation := .established, seized := .established,
    transferredToAuthority := .negated, elapsedMinutes := some 10})[2]? =
    some .negated := by decide
example : (licenceProcedure.expected {
    onDutyOfficer := .established, considersRevocation := .established, seized := .established,
    transferredToAuthority := .negated, elapsedMinutes := some 1440})[2]? =
    some .negated := by decide
example : (licenceProcedure.expected {
    onDutyOfficer := .established, considersRevocation := .established, seized := .established,
    transferredToAuthority := .negated, elapsedMinutes := some 1441})[2]? =
    some .established := by decide
example : (licenceProcedure.expected {
    onDutyOfficer := .established, considersRevocation := .established, seized := .established,
    transferredToAuthority := .negated})[2]? =
    some .undetermined := by decide
example : (licenceProcedure.expected {
    onDutyOfficer := .established, considersRevocation := .established, seized := .established,
    transferredToAuthority := .undetermined, elapsedMinutes := some 1440})[2]? =
    some .negated := by decide
example : (licenceProcedure.expected {
    onDutyOfficer := .established, considersRevocation := .established, seized := .established,
    transferredToAuthority := .undetermined, elapsedMinutes := some 1441})[2]? =
    some .undetermined := by decide
example : (licenceProcedure.expected {
    onDutyOfficer := .established, considersRevocation := .established, seized := .established,
    transferredToAuthority := .established, elapsedMinutes := some 1441})[2]? =
    some .undetermined := by decide
example : (licenceProcedure.expected {
    onDutyOfficer := .established, considersRevocation := .established, seized := .established,
    transferredToAuthority := .established, elapsedMinutes := some 10})[2]? =
    some .negated := by decide
example : (licenceProcedure.expected {
    onDutyOfficer := .established,
    considersRevocation := .established,
    seized := .established,
    transferredToAuthority := .established,
    transferMinutes := some 1440})[2]? =
    some .negated := by decide
example : (licenceProcedure.expected {
    onDutyOfficer := .established,
    considersRevocation := .established,
    seized := .established,
    transferredToAuthority := .established,
    transferMinutes := some 1441})[2]? =
    some .established := by decide
example : (licenceProcedure.expected {
    onDutyOfficer := .established,
    considersSuspension := .established,
    seized := .negated})[1]? =
    some .negated := by decide
example : (licenceProcedure.expected {
    trafficAuthority := .established,
    suspended := .established,
    issuedDecision := .negated})[6]? =
    some .established := by decide
example : (licenceProcedure.expected {
    trafficAuthority := .established,
    revoked := .established,
    issuedDecision := .established})[6]? =
    some .negated := by decide

example :
    [licenceProcedureP1.reading,
     licenceProcedureP2.reading,
     licenceProcedureP3.reading].map
      (fun r => (r.source.provision.article, r.source.provision.paragraph)) =
    [(110, "1"), (110, "2"), (110, "3")] := rfl

/-! ### 第111条　本法行政拘留须由列明机关裁决，机关未核与明确不属分开。
适用于本法全部行政拘留。机关身份冲突时待核，仅判断类别，不判断地域管辖。
以下枚举为核对问题。结果按款项顺序排列，未提供的事实保留待核。 -/

@[legal_model] structure DetentionDecisionFacts where
  underAct : FactStatus := .undetermined
  administrativeDetention : FactStatus := .undetermined
  authority : Option Decider := none
  outsideList : FactStatus := .undetermined

@[legal_model, legal_non_action] inductive DetentionDecisionPoint where
  | competent
  deriving DecidableEq, Repr

@[legal_model] def detentionDecisionP1 : LegalModel (List DetentionDecisionPoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 111) "1"
    "对违反本法规定予以拘留的行政处罚，由县、市公安局、公安分局或者相当于县一级的公安机关裁决。").literalModel
    "本法行政拘留须由列明机关裁决，机关未核与明确不属分开。" "第111条第1款，问题顺序对应下列结果。"
    [.competent]

@[legal_model] def detentionDecisionP1Terms : LegalModel.EnumerationMapping detentionDecisionP1 :=
  detentionDecisionP1.mapSingle
    "对违反本法规定予以拘留的行政处罚，由县、市公安局、公安分局或者相当于县一级的公安机关裁决。"

@[legal_model] def detentionDecision : LegalModel (DetentionDecisionFacts → List FactStatus) :=
  ⟨{ source := detentionDecisionP1.reading.source
     methods := [.literal]
     supporting := []
     conclusion := "本法行政拘留须由列明机关裁决，机关未核与明确不属分开。"
     scopeNote := "适用于本法全部行政拘留。机关身份冲突时待核，仅判断类别，不判断地域管辖。" },
   fun x =>
     let listed : FactStatus := match x.authority, x.outsideList with
       | some _, .established => .undetermined
       | some _, _ => .established
       | none, .established => .negated
       | none, _ => .undetermined
     (detentionDecisionP1.expected).map fun
       | .competent => (x.underAct.and x.administrativeDetention).and listed⟩

theorem detention_decision_results (x : DetentionDecisionFacts) :
    detentionDecision.expected x =
      let listed : FactStatus := match x.authority, x.outsideList with
        | some _, .established => .undetermined
        | some _, _ => .established
        | none, .established => .negated
        | none, _ => .undetermined
      [(x.underAct.and x.administrativeDetention).and listed] := by rfl

example : (detentionDecision.expected {
    underAct := .established,
    administrativeDetention := .established,
    authority := some .branch})[0]? =
    some .established := by decide
example : (detentionDecision.expected {
    underAct := .established,
    administrativeDetention := .established,
    outsideList := .established})[0]? =
    some .negated := by decide
example : (detentionDecision.expected {underAct := .established, administrativeDetention := .established})[0]? =
    some .undetermined := by decide
example : (detentionDecision.expected {
    underAct := .established,
    administrativeDetention := .established,
    authority := some .branch,
    outsideList := .established})[0]? =
    some .undetermined := by decide

example :
    [detentionDecisionP1.reading].map
      (fun r => (r.source.provision.article, r.source.provision.paragraph)) =
    [(111, "1")] := rfl

end CnLaw.Semantics.Administrative.RoadTraffic.SanctionProcedure
