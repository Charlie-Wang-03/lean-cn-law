import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Procedural.Extradition.ExtraditionReview
import CnLaw.Semantics.Procedural.Extradition.RequestAssessment
import CnLaw.Semantics.Procedural.ExtraditionAndIntlCriminalAssistance.ExtraditionReviewAndCustody

/-!
# 《中华人民共和国引渡法》高院裁定、报请、复核与送交的相对日序
2000-12-28 公布施行，https://zfgb.fujian.gov.cn/7261 ，第24至28条。
第24条第1款只取实际主裁定类别。模型不为暂缓说明及第2款财物裁定另起算。
第26条核准、撤销发回或直接变更由最高法依法判断。第27条必要时经外交部
要求请求国三十日内补充材料，不能据此给本轮复核设定三十日上限。
以下日差含报请至本轮完成的全部时间。仅比较相对整日，触发后当日可行动，
不选定法定首日口径，不推断假日顺延、日内先后、实际收件、等待义务或救济。
-/

namespace CnLaw.Semantics.Procedural.ExtraditionAndIntlCriminalAssistance.ReviewTimeline

open CnLaw CnLaw.Organization CnLaw.Semantics.ExtraditionReview
open CnLaw.Semantics.Extradition.RequestAssessment
open CnLaw.Semantics.Procedural.ExtraditionAndIntlCriminalAssistance.ExtraditionReviewAndCustody

/-- 起点、适用主裁定及日数。第二款另以本人不服为必要条件。 -/
@[legal_model, legal_non_action] inductive Period where
  | fromRuling (kind : HpcRulingKind) (days : Nat)
  | fromReadingOnObjection (kind : HpcRulingKind) (days : Nat)
  deriving DecidableEq, Repr

@[legal_model] def referralTerms : LegalModel (List Period) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_006", "2000-12-28", .ordinary 25, "1"⟩,
     "高级人民法院作出符合引渡条件或者不引渡的裁定后，应当向被请求引渡人宣读，并在作出裁定之日起七日内将裁定书连同有关材料报请最高人民法院复核。"⟩
    "高院对两类主裁定都应向本人宣读并连同有关材料报请最高法复核。"
    "七日只限报请，自作出起算。宣读与报请均不早于作出，二者不设固定先后。"
    [.fromRuling .eligibleForExtradition 7, .fromRuling .nonExtradition 7]
    (supporting := [hpcRulingKinds.asRelatedSupport "第24条主裁定类别。"] ++
      hpcRulingKinds.reading.supporting)

@[legal_model] def referralTermsMap : LegalModel.EnumerationMapping referralTerms :=
  referralTerms.mapSingleExplicit
    "高级人民法院作出符合引渡条件或者不引渡的裁定后，应当向被请求引渡人宣读，并在作出裁定之日起七日内将裁定书连同有关材料报请最高人民法院复核"
    [.fromRuling .eligibleForExtradition 7, .fromRuling .nonExtradition 7]

/-- 第25条第1款。删去有关材料后事项无法精确解码，保留待定。 -/
@[norm_projection] def referralProjection : LegalModel.EnumerationProjection referralTerms :=
  referralTermsMap.statement .duty "高级人民法院"
    (decode := referralTermsMap.decodeExact
      "向被请求引渡人宣读裁定，并在作出裁定之日起七日内将裁定书连同有关材料报请最高人民法院复核"
      "高级人民法院作出符合引渡条件或者不引渡的裁定后，应当向被请求引渡人宣读，并在作出裁定之日起七日内将裁定书连同有关材料报请最高人民法院复核")
    (prerequisites := ["高级人民法院作出符合引渡条件或者不引渡的裁定"])
    (proceduralTiming := some "作出裁定之日起七日内")
    (wrongActors := ["最高人民法院"])
    (variants := [(fun text => text.replace "连同有关材料" "", none)])

@[legal_model] def opinionTerms : LegalModel (List Period) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_006", "2000-12-28", .ordinary 25, "2"⟩,
     "被请求引渡人对高级人民法院作出符合引渡条件的裁定不服的，被请求引渡人及其委托的中国律师可以在人民法院向被请求引渡人宣读裁定之日起十日内，向最高人民法院提出意见。"⟩
    "本人不服符合条件裁定时，本人及其委托的中国律师可向最高法提出意见。"
    "十日自法院向本人宣读起算。律师自己的异议不能替代本人不服。"
    [.fromReadingOnObjection .eligibleForExtradition 10]

@[legal_model] def opinionTermsMap : LegalModel.EnumerationMapping opinionTerms :=
  opinionTerms.mapSingleExplicit
    "被请求引渡人对高级人民法院作出符合引渡条件的裁定不服的，被请求引渡人及其委托的中国律师可以在人民法院向被请求引渡人宣读裁定之日起十日内，向最高人民法院提出意见"
    [.fromReadingOnObjection .eligibleForExtradition 10]

/-- 第25条第2款。改换受理法院改变事项，区别于提出人字段不符。 -/
@[norm_projection] def opinionProjection : LegalModel.EnumerationProjection opinionTerms :=
  opinionTermsMap.statement .right "被请求引渡人及其委托的中国律师"
    (decode := opinionTermsMap.decodeExact "向最高人民法院提出意见"
      "被请求引渡人对高级人民法院作出符合引渡条件的裁定不服的，被请求引渡人及其委托的中国律师可以在人民法院向被请求引渡人宣读裁定之日起十日内，向最高人民法院提出意见")
    (prerequisites := ["被请求引渡人对高级人民法院作出符合引渡条件的裁定不服"])
    (proceduralTiming := some "人民法院向被请求引渡人宣读裁定之日起十日内")
    (wrongActors := ["请求国"])
    (variants := [(fun text => text.replace "最高人民法院" "高级人民法院", none)])

/-- 按各期起点独立复算末日，与既有日期谓词核对。 -/
@[legal_model] def lastDays : LegalModel (Nat → Nat → Bool → Bool → Period → HpcRulingKind × Nat) :=
  LegalModel.literal referralTerms.reading.source
    "以作出日和宣读日分别计算两期末日。"
    "只作连续日历下的敏感性比较，计入首日时偏移量减一。"
    (fun made readDay rc oc p => match p with
      | .fromRuling r n => (r, made + (n - rc.toNat))
      | .fromReadingOnObjection r n => (r, readDay + (n - oc.toNat)))
    (supporting := [opinionTerms.asRelatedSupport "意见期的起算点与长度。"])

theorem projected_deadlines (made readDay : Nat) (rc oc : Bool) :
    referralTerms.expected.map (lastDays.expected made readDay rc oc) =
      hpcRulingKinds.expected.map (fun r => (r, reportEnd made rc)) ∧
    opinionTerms.expected.map (lastDays.expected made readDay rc oc) =
      [(.eligibleForExtradition, opinionEnd readDay oc)] := by
  cases rc <;> cases oc <;> exact ⟨rfl, rfl⟩

/-- 主体与受理机关已核实。无资料与已查明不适用分开，未定不代入旧布尔参数。 -/
@[legal_model] def opinionDate :
    LegalModel (Option HpcRulingKind → FactStatus → Option Nat → Nat → Bool → FactStatus) :=
  opinionTerms.withExpected (fun ruling objection reading day oc =>
    match ruling, objection, reading with
    | some .nonExtradition, _, _ | _, .negated, _ => .negated
    | some .eligibleForExtradition, .established, some d =>
        FactStatus.ofBool (decide (timelyOpinion .eligible true d day oc))
    | _, _, _ => .undetermined)
    (scopeNote := "核对指定提出人向最高法提出意见的适用条件及日期。须核对完整裁定与异议范围。仅见其他项不符合时，所争项类别留空。核实该范围不引渡或本人并不反对即排除本款，其他缺项待核。")

/-- 已知任一主裁定作出，且报送对象、裁定书及材料均已核实时，只判断报请日期。 -/
@[legal_model] def reportDate : LegalModel (Nat → Nat → Bool → Prop) :=
  referralTerms.withExpected timelyReport
    (scopeNote := "限两类主裁定向最高法报请的日期。宣读义务单独存在，不从按时报请推断已经宣读。")

theorem report_date_iff (made reported : Nat) (rc : Bool) :
    reportDate.expected made reported rc ↔
      made ≤ reported ∧ reported ≤ made + (if rc then 6 else 7) := by
  rfl

/-- 对全部输入区分明确排除与证据欠缺。仅在本人不服及裁定类别均确定适用后验日。 -/
theorem opinion_status (r : Option HpcRulingKind) (o : FactStatus)
    (reading : Option Nat) (day : Nat) (oc : Bool) :
    opinionDate.expected r o reading day oc =
      if r = some .nonExtradition ∨ o = .negated then .negated
      else if r = some .eligibleForExtradition ∧ o = .established then
        match reading with
        | none => .undetermined
        | some d =>
          if d ≤ day ∧ day ≤ d + (if oc then 9 else 10) then .established else .negated
      else .undetermined := by
  cases r with
  | none => cases o <;> rfl
  | some kind =>
    cases kind <;> cases o <;> cases reading <;> try rfl
    rename_i d
    by_cases h : d ≤ day ∧ day ≤ d + (if oc then 9 else 10)
    · have ht : timelyOpinion .eligible true d day oc := ⟨rfl, rfl, h⟩
      simp [opinionDate, LegalModel.withExpected, FactStatus.ofBool, ht, h]
    · have ht : ¬ timelyOpinion .eligible true d day oc := fun x => h x.2.2
      simp [opinionDate, LegalModel.withExpected, FactStatus.ofBool, ht, h]

theorem later_established_iff (r : HpcRulingKind) (objection : FactStatus)
    (readDay finished : Nat) (oc : Bool) :
    (∃ day, opinionDate.expected (some r) objection (some readDay) day oc = .established ∧
      finished < day) ↔
    r = .eligibleForExtradition ∧ objection = .established ∧ finished < opinionEnd readDay oc := by
  cases r <;> cases objection
  · have eq (day : Nat) :
        opinionDate.expected (some .eligibleForExtradition) .established (some readDay) day oc =
          .established ↔ timelyOpinion .eligible true readDay day oc := by
      by_cases h : timelyOpinion .eligible true readDay day oc <;>
        simp [opinionDate, LegalModel.withExpected, FactStatus.ofBool, h]
    simp only [eq]
    simpa using later_opinion_iff .eligible true readDay finished oc
  all_goals simp [opinionDate, LegalModel.withExpected]

/-- shared 指两期首日必须同口径。界只保证存在较晚日期，不要求实际等待。
量词针对确证，未能确证不推出无权提出。 -/
theorem uniform_later_iff (made readDay lag : Nat) (r : HpcRulingKind)
    (objection : FactStatus) (shared : Bool) (h : made ≤ readDay) :
    (∀ (rc oc : Bool), (shared = true → rc = oc) → ∀ reported, reportDate.expected made reported rc →
      ∃ day, opinionDate.expected (some r) objection (some readDay) day oc = .established ∧
        reported + lag < day) ↔
    r = .eligibleForExtradition ∧ objection = .established ∧
      lag < readDay - made + (if shared then 3 else 2) := by
  constructor
  · intro allDays
    have ht := (deadline_boundaries made readDay false (!shared)).1
    obtain ⟨hr, ho, hb⟩ := (later_established_iff ..).mp
      (allDays false (!shared) (by intro hs; simp [hs]) _ ht)
    refine ⟨hr, ho, ?_⟩
    cases shared <;> simp [reportEnd, opinionEnd] at hb ⊢ <;> omega
  · rintro ⟨hr, ho, hb⟩ rc oc hc reported ht
    refine (later_established_iff ..).mpr ⟨hr, ho, ?_⟩
    cases shared <;> cases rc <;> cases oc <;>
      simp [report_date_iff, opinionEnd] at hc ht hb ⊢ <;> omega

/-- 第28条第1款只在最高法实际核准或变更后接续。首个计期日距该裁定
offset 日，连续计日。仅问所有合规送交并同时送达之后是否仍有较晚期内日。 -/
theorem after_delivery_iff (made readDay lag offset : Nat) (r : HpcRulingKind)
    (objection : FactStatus) (shared : Bool) (h : made ≤ readDay) :
    (∀ k, delivery.expected (some k) .established = .established →
      ∀ (rc oc : Bool), (shared = true → rc = oc) → ∀ reported, reportDate.expected made reported rc →
      ∃ day, opinionDate.expected (some r) objection (some readDay) day oc = .established ∧
        reported + (lag + offset + k) < day) ↔
    r = .eligibleForExtradition ∧ objection = .established ∧
      lag + offset + 6 < readDay - made + (if shared then 3 else 2) := by
  constructor
  · intro allDays
    exact (uniform_later_iff made readDay _ r objection shared h).mp
      (allDays 6 (delivery_edges .established).2.1)
  · rintro ⟨hr, ho, hb⟩ k hk
    obtain ⟨⟨n, hn, hle⟩, _⟩ := (delivery_iff ..).mp hk
    have : k = n := Option.some.inj hn
    exact (uniform_later_iff made readDay _ r objection shared h).mpr ⟨hr, ho, by omega⟩

end CnLaw.Semantics.Procedural.ExtraditionAndIntlCriminalAssistance.ReviewTimeline
