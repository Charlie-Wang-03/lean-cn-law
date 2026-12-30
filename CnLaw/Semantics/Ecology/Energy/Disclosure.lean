import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国能源法（2024-11-08 通过，第80条规定自 2025-01-01 起施行）
国家能源局转载中国人大网 https://www.nea.gov.cn/2024-11/09/c_1310787187.htm

先按第36、43、45、65条核对各项信息义务，再按第72条逐项判断初始处理与拒不改正罚款。
仅核对本法直接适用时的构成和法定幅度，不推定具体管辖、减免或数行为并罚。
FactStatus 区分成立、否定和待定。履行输入均为正向，金额为整数分。
-/

namespace CnLaw.Semantics.Energy
open CnLaw CnLaw.Organization

@[legal_source] def art36p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_024", "2024-11-08", 36, "1"⟩
  quotation := "承担电力、燃气、热力等能源供应的企业，应当依照法律、法规和国家有关规定，保障营业区域内的能源用户获得安全、持续、可靠的能源供应服务，没有法定或者约定事由不得拒绝或者中断能源供应服务，不得擅自提高价格、违法收取费用、减少供应数量或者限制购买数量。"

@[legal_source] def art36p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_024", "2024-11-08", 36, "2"⟩
  quotation := "前款规定的企业应当公示服务规范、收费标准和投诉渠道等，并为能源用户提供公共查询服务。"

@[legal_source] def art43p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_024", "2024-11-08", 43, "2"⟩
  quotation := "能源输送管网设施运营企业应当完善公平接入和使用机制，按照规定公开能源输送管网设施接入和输送能力以及运行情况的信息，向符合条件的企业等经营主体公平、无歧视开放并提供能源输送服务。"

@[legal_source] def art45p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_024", "2024-11-08", 45, "2"⟩
  quotation := "依法实行政府定价或者政府指导价的能源价格，定价权限和具体适用范围以中央和地方的定价目录为依据。制定、调整实行政府定价或者政府指导价的能源价格，应当遵守《中华人民共和国价格法》等法律、行政法规和国家有关规定。能源企业应当按照规定及时、真实、准确提供价格成本等相关数据。"

@[legal_source] def art65p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_024", "2024-11-08", 65, "2"⟩
  quotation := "有关单位应当按照规定向能源主管部门和其他有关部门报送相关信息。"

@[legal_source] def art72p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_024", "2024-11-08", 72, "1"⟩
  quotation := "违反本法规定，有下列情形之一的，由县级以上人民政府能源主管部门或者其他有关部门按照职责分工责令改正，给予警告或者通报批评；拒不改正的，处十万元以上二十万元以下的罚款：（一）承担电力、燃气、热力等能源供应的企业未公示服务规范、收费标准和投诉渠道等，或者未为能源用户提供公共查询服务；（二）能源输送管网设施运营企业未按照规定公开能源输送管网设施接入和输送能力以及运行情况信息；（三）能源企业未按照规定提供价格成本等相关数据；（四）有关单位未按照规定向能源主管部门或者其他有关部门报送相关信息。"

/-- 第36条第2款。公示是否完整按适用范围核定，公共查询另查。 -/
@[legal_model] def supply : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art36p2
     supporting := [⟨art36p1, .relatedProvision, "前款限定承担能源供应的企业。"⟩]
     methods := [.literal, .systematic]
     conclusion := "并列义务不能互相替代，公示不完整或未提供查询均构成该项违反。"
     scopeNote := "不把列举的能源种类或公示事项封闭化，不判断拒供。"
     externalFacts := ["主体资格、含服务规范、收费标准和投诉渠道等的完整公示、公共查询服务。"] },
   fun supplier published query => supplier.and (published.and query).not⟩

/-- 供应企业缺公示或缺查询即违反，主体排除或两项均履行时否定。 -/
theorem supply_status (s p q : FactStatus) :
    supply.expected s p q =
      if s = .established ∧ (p = .negated ∨ q = .negated) then .established
      else if s = .negated ∨ (p = .established ∧ q = .established) then .negated else .undetermined := by
  cases s <;> cases p <;> cases q <;> decide

theorem supply_iff (s p q : FactStatus) :
    supply.expected s p q = .established ↔
    s = .established ∧ (p = .negated ∨ q = .negated) := by
  cases s <;> cases p <;> cases q <;> decide

/-- 第43条第2款。只取信息公开部分，区分第71条的开放和输送服务。 -/
@[legal_model] def network : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art43p2
     methods := [.literal]
     conclusion := "接入和输送能力信息与运行情况信息均须按规定公开。"
     scopeNote := "仅适用于能源输送管网设施运营企业，不以发生经济损失为要件。"
     externalFacts := ["运营企业身份、两组信息各自按规定公开的情况。"] },
   fun operator capacity operation => operator.and (capacity.and operation).not⟩

theorem network_iff (o c r : FactStatus) :
    network.expected o c r = .established ↔
    o = .established ∧ (c = .negated ∨ r = .negated) := by
  cases o <;> cases c <;> cases r <;> decide

/-- 第45条第2款末句。分别核对有无提供及质量要求。 -/
@[legal_model] def costs :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art45p2
     methods := [.literal]
     conclusion := "仅有提交记录不足以证明按规定履行，及时、真实、准确须同时满足。"
     scopeNote := "只判断本次数据提供义务，未从定价方式自行推导适用范围或期限。"
     externalFacts := ["能源企业本次负有义务、所需数据按要求提供的情况、及时性、真实性、准确性。"] },
   fun bound supplied timely truthful accurate =>
     bound.and (FactStatus.all [supplied, timely, truthful, accurate]).not⟩

theorem costs_iff (b s t h a : FactStatus) :
    costs.expected b s t h a = .established ↔
    b = .established ∧ (s = .negated ∨ t = .negated ∨ h = .negated ∨ a = .negated) := by
  simp only [costs, FactStatus.and_eq_established_iff]
  cases s <;> cases t <;> cases h <;> cases a <;> simp [FactStatus.all, FactStatus.and, FactStatus.not]

/-- 第65条第2款。对同一有关单位依规定分别核定两类收件对象。 -/
@[legal_model] def reporting :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art65p2
     supporting := [⟨art72p1, .relatedProvision, "第（四）项以或者连接两类部门。"⟩]
     methods := [.literal, .systematic]
     conclusion := "逐对象核对，任一应报对象漏报即可。向一方报送不当然免除另一方的义务。"
     scopeNote := "按照规定确定各自应报范围，不一律要求双报，也不允许自行任选一方。"
     externalFacts := ["有关单位对能源主管部门、其他有关部门各自是否应报及是否按规定报送。"] },
   fun dueEnergy sentEnergy dueOther sentOther =>
     (dueEnergy.and sentEnergy.not).or (dueOther.and sentOther.not)⟩

theorem reporting_iff (e s o t : FactStatus) :
    reporting.expected e s o t = .established ↔
    (e = .established ∧ s = .negated) ∨ (o = .established ∧ t = .negated) := by
  cases e <;> cases s <;> cases o <;> cases t <;> decide

-- 已向能源主管部门报送，另一类部门是否应报仍待核定。
example : reporting.expected .established .established .undetermined .negated = .undetermined ∧
    reporting.expected .established .established .negated .negated = .negated ∧
    reporting.expected .established .established .established .negated = .established := by decide

/-- 第72条四项的主体类别，按项适用，同一单位可兼有多种身份。 -/
@[legal_model, legal_non_action] inductive Subject where
  | supplier | operator | enterprise | reportingUnit
  deriving DecidableEq

@[legal_model] def subjects : LegalModel (List Subject) :=
  ⟨{ source := art72p1
     methods := [.literal]
     conclusion := "按四项分别识别供能、管网、价格数据和监管报送义务主体。"
     scopeNote := "仅列本条各项使用的主体身份，不按企业名称推断资格。" },
   [.supplier, .operator, .enterprise, .reportingUnit]⟩

@[legal_model] def subjectMapping : LegalModel.EnumerationMapping subjects :=
  { entries := [("承担电力、燃气、热力等能源供应的企业", [.supplier]),
                ("能源输送管网设施运营企业", [.operator]),
                ("能源企业", [.enterprise]), ("有关单位", [.reportingUnit])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 同一单位的逐项核定事实。默认未决，不能从未填写推断违法或履行。 -/
@[legal_model] structure Facts where
  supplier : FactStatus := .undetermined
  published : FactStatus := .undetermined
  query : FactStatus := .undetermined
  operator : FactStatus := .undetermined
  capacity : FactStatus := .undetermined
  operation : FactStatus := .undetermined
  costDuty : FactStatus := .undetermined
  supplied : FactStatus := .undetermined
  timely : FactStatus := .undetermined
  truthful : FactStatus := .undetermined
  accurate : FactStatus := .undetermined
  dueEnergy : FactStatus := .undetermined
  sentEnergy : FactStatus := .undetermined
  dueOther : FactStatus := .undetermined
  sentOther : FactStatus := .undetermined

/-- 逐项判断是否触发责令改正和警告或通报批评，不要求其余三项也成立。 -/
@[legal_model] def initial : LegalModel (Facts → Subject → FactStatus) :=
  ⟨{ source := art72p1
     supporting := [⟨art36p2, .relatedProvision, "第（一）项公示和查询。"⟩,
                    ⟨art43p2, .relatedProvision, "第（二）项信息公开。"⟩,
                    ⟨art45p2, .relatedProvision, "第（三）项数据提供。"⟩,
                    ⟨art65p2, .relatedProvision, "第（四）项信息报送。"⟩]
     methods := [.literal, .systematic]
     conclusion := "任一项违反即触发初始处理，不以拒不改正为条件。"
     scopeNote := "县级以上人民政府能源主管部门或者其他有关部门按职责分工处理，不选择具体机关或警告方式。"
     externalFacts := ["同一事项的主体及履行情况按各义务核定。"] },
   fun f s => match s with
     | .supplier => supply.expected f.supplier f.published f.query
     | .operator => network.expected f.operator f.capacity f.operation
     | .enterprise => costs.expected f.costDuty f.supplied f.timely f.truthful f.accurate
     | .reportingUnit => reporting.expected f.dueEnergy f.sentEnergy f.dueOther f.sentOther⟩

/-- 四项取其一，核对枚举和实际触发条件。 -/
theorem initial_iff (f : Facts) :
    (∃ s ∈ subjects.expected, initial.expected f s = .established) ↔
    (f.supplier = .established ∧ (f.published = .negated ∨ f.query = .negated)) ∨
    (f.operator = .established ∧ (f.capacity = .negated ∨ f.operation = .negated)) ∨
    (f.costDuty = .established ∧ (f.supplied = .negated ∨ f.timely = .negated ∨
      f.truthful = .negated ∨ f.accurate = .negated)) ∨
    (f.dueEnergy = .established ∧ f.sentEnergy = .negated) ∨
    (f.dueOther = .established ∧ f.sentOther = .negated) := by
  simp [subjects, initial, supply_iff, network_iff, costs_iff, reporting_iff]

/-- 按同一项的责令改正及拒不改正事实核定拟处罚款。 -/
@[legal_model] def fine : LegalModel (Facts → Subject → FactStatus → Nat → FactStatus) :=
  ⟨{ source := art72p1
     methods := [.literal]
     conclusion := "对应违反及拒不改正均成立才进入罚款，以上、以下均含本数。"
     scopeNote := "只检验第72条通常幅度，不决定具体金额或一般法上的减免。"
     assumptions := ["金额以分计，零表示未处罚款。"]
     externalFacts := ["就该项违法经责令改正后拒不改正，不能仅凭初次违反推定。"] },
   fun f s refusal fen =>
     if 10000000 ≤ fen ∧ fen ≤ 20000000 then (initial.expected f s).and refusal
     else .negated⟩

theorem fine_iff (f : Facts) (s : Subject) (r : FactStatus) (n : Nat) :
    fine.expected f s r n = .established ↔
    initial.expected f s = .established ∧ r = .established ∧
    10000000 ≤ n ∧ n ≤ 20000000 := by
  by_cases h : 10000000 ≤ n ∧ n ≤ 20000000
  · simp [fine, h.1, h.2, FactStatus.and_eq_established_iff]
  · simp [fine, h]

theorem refusal_pending (f : Facts) (s : Subject) (n : Nat)
    (h : initial.expected f s = .established) :
    fine.expected f s .undetermined n = .undetermined ↔
    10000000 ≤ n ∧ n ≤ 20000000 := by
  simp [fine, h, FactStatus.and]

-- 公示齐全但未提供查询。两端可取，向外差一分即不在幅度内。
example :
    let f : Facts := { supplier := .established, published := .established, query := .negated }
    initial.expected f .supplier = .established ∧
    fine.expected f .supplier .negated 10000000 = .negated ∧
    fine.expected f .supplier .established 9999999 = .negated ∧
    fine.expected f .supplier .established 10000000 = .established ∧
    fine.expected f .supplier .established 20000000 = .established ∧
    fine.expected f .supplier .established 20000001 = .negated ∧
    fine.expected f .operator .established 10000000 = .undetermined := by decide

end CnLaw.Semantics.Energy
