import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国证券法》证券存管、登记与交收保障
2019-12-28 修订，2020-03-01 施行。第151、155条选段。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_725883cb6dda4fdf965a3d14358e279f.html

逐笔核查。涉及机构的角色均指证券登记结算机构。主体不符或证据冲突时，
将相应主体或事实记为未定。缺项只指所查要求尚未做到，不裁判责任。
-/
namespace CnLaw.Semantics.CivilCommercial.SecuritiesSettlement.CustodyAndDelivery
open CnLaw CnLaw.Organization

/-- 外部核定的适用域。只有确定在域内才输出判断。 -/
@[legal_auxiliary "对三值数据按已核实的输入范围屏蔽结果"]
private def scopedFact (scope result : FactStatus) : FactStatus :=
  if scope = .established then result else .undetermined


@[legal_model] def holderRecord :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 151 "2"
       "证券登记结算机构应当根据证券登记结算的结果，确认证券持有人持有证券的事实，提供证券持有人登记资料。"
     methods := [.literal]
     conclusion := "分别查确认持有事实、提供登记资料是否依据登记结算结果。"
     scopeNote := "两项履行独立核查，不用一项推定另一项。"
     externalFacts := ["机构身份、确认、提供两项行为各自是否发生、各自所据是否为登记结算结果。"] },
   fun agency confirmed basis supplied source =>
     (scopedFact agency (basis.and confirmed), scopedFact agency (source.and supplied))⟩

theorem holder_record_status (agency confirmed basis supplied source : FactStatus) :
    holderRecord.expected agency confirmed basis supplied source =
      if agency = .established then (basis.and confirmed, source.and supplied)
      else (.undetermined, .undetermined) := by
  cases agency <;> rfl

-- 提供资料的依据待核，不影响已核实的确认行为，也不能据此否定提供项。
example : holderRecord.expected .established .established .established .established .undetermined =
    (.established, .undetermined) := rfl

theorem holder_record_checks (c b s t : FactStatus) :
    let r := holderRecord.expected .established c b s t
    (r.1 = .established ↔ b = .established ∧ c = .established) ∧
    (r.2 = .established ↔ t = .established ∧ s = .established) := by
  exact ⟨FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_established_iff _ _⟩

theorem holder_record_scope (a c b s t : FactStatus) (h : a ≠ .established) :
    holderRecord.expected a c b s t = (.undetermined, .undetermined) := by
  simp [holderRecord, scopedFact, h]

@[legal_model] def fundCustody :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 155 "1"
       "证券结算风险基金应当存入指定银行的专门账户，实行专项管理。"
     methods := [.literal]
     conclusion := "指定银行与专门账户须同时满足，另查专项管理。"
     scopeNote := "只查证券结算风险基金的实际保管。"
     externalFacts := ["所查财产确为证券结算风险基金、存入的银行是否指定、账户是否专用、是否专项管理。"] },
   fun fund designated special managed =>
     (scopedFact fund (designated.and special), scopedFact fund managed)⟩

@[legal_model] def fundRecourse :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 155 "2"
       "证券登记结算机构以证券结算风险基金赔偿后，应当向有关责任人追偿。"
     methods := [.literal]
     conclusion := "以该基金赔偿后触发追偿义务，另核对有关责任人的追偿是否仍缺。"
     scopeNote := "追偿行为不要求已经追回款项。"
     externalFacts := ["机构身份、已用基金赔偿、赔偿后向有关责任人追偿的事实。"] },
   fun agency paid pursued =>
     if paid = .negated ∧ pursued = .established then (.undetermined, .undetermined)
     else (scopedFact agency paid, scopedFact agency (paid.and pursued.not))⟩

theorem settlement_fund_status (designated special managed : FactStatus) :
    (fundCustody.expected .established designated special managed).1 = designated.and special ∧
    (fundCustody.expected .established designated special managed).2 = managed := by
  exact ⟨rfl, rfl⟩

-- 只改变专项管理，指定银行专户存放仍成立。
example : fundCustody.expected .established .established .established .negated =
    (.established, .negated) := rfl

example : fundCustody.expected .established .established .established .established =
    (.established, .established) := rfl

theorem settlement_fund_controls (d s m : FactStatus) :
    fundCustody.expected .established d s m = (.established, .established) ↔
      (d = .established ∧ s = .established) ∧ m = .established := by
  simp [fundCustody, scopedFact, FactStatus.and_eq_established_iff]

theorem settlement_recourse_status (agency paid pursued : FactStatus) :
    fundRecourse.expected agency paid pursued =
      if agency = .established then
        if paid = .negated ∧ pursued = .established then (.undetermined, .undetermined)
        else (paid, paid.and pursued.not)
      else (.undetermined, .undetermined) := by
  cases agency <;> cases paid <;> cases pursued <;> decide

example : fundRecourse.expected .established .negated .negated = (.negated, .negated) := rfl

theorem settlement_recourse_gap (a p r : FactStatus) :
    (fundRecourse.expected a p r).2 = .established ↔
      a = .established ∧ p = .established ∧ r = .negated := by
  cases a <;> cases p <;> cases r <;> decide

-- 否认赔偿却确认在该次赔偿后追偿，两项退回核对。
theorem settlement_recourse_conflict (a : FactStatus) :
    fundRecourse.expected a .negated .established = (.undetermined, .undetermined) := by
  cases a <;> decide

theorem settlement_recourse_after_payment (m r : FactStatus) :
    fundCustody.expected .established .negated .established m = (.negated, m) ∧
    fundRecourse.expected .established .established r = (.established, r.not) := by
  cases r <;> exact ⟨rfl, rfl⟩
example : holderRecord.expected .established .established .established .established .negated =
    (.established, .negated) := rfl

theorem settlement_fund_scope (f d s m : FactStatus) :
    fundCustody.expected f d s m =
      if f = .established then (d.and s, m) else (.undetermined, .undetermined) := by
  cases f <;> rfl

example : fundCustody.expected .undetermined .established .established .negated =
    (.undetermined, .undetermined) := rfl

example :
    [holderRecord.reading, fundCustody.reading, fundRecourse.reading].map
      (fun r => ((r.source.provision.article, r.source.provision.paragraph), r.supporting.length)) =
      [((151,"2"),0), ((155,"1"),0), ((155,"2"),0)] := rfl

end CnLaw.Semantics.CivilCommercial.SecuritiesSettlement.CustodyAndDelivery
