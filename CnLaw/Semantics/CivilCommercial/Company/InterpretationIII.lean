import CnLaw.Kernel.Organization
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders

/-!
# 公司法司法解释（三）中的出资追索、名义抗辩与冒名登记

最高人民法院重公布全文 https://www.court.gov.cn/fabu/xiangqing/282631.html
修改决定法释〔2020〕18号，2020-12-23通过，2021-01-01施行。仅用于已核定适用
本版的案件。主法修订后的衔接另核，不以起诉日推定适用。司法解释用待登记键。
各项分别判断指定请求或抗辩的条文效果。否定只排除此路径，待核不分配举证责任。
-/
namespace CnLaw.Semantics.CompanyLaw.InterpretationIII

open CnLaw CnLaw.Organization

/-- 独立用否定优先的真值表描述全部要件。 -/
@[legal_auxiliary "三值合取的全称规格"]
def joint (xs : List FactStatus) : FactStatus :=
  if .negated ∈ xs then .negated
  else if .undetermined ∈ xs then .undetermined else .established

@[legal_auxiliary "由内核合取引理核对真值表"]
private theorem joint_spec (xs : List FactStatus) : FactStatus.all xs = joint xs := by
  unfold joint
  split
  · exact (FactStatus.all_eq_negated_iff xs).2 ⟨_, by assumption, rfl⟩
  · rename_i hn
    split
    · exact (FactStatus.all_eq_undetermined_iff xs).2
        ⟨fun x hx h => hn (h ▸ hx), _, by assumption, rfl⟩
    · rename_i hu
      apply (FactStatus.all_eq_established_iff xs).2
      intro x hx
      cases x
      · rfl
      · exact (hn hx).elim
      · exact (hu hx).elim

/-- 第十三条第二款。就同一出资义务核对公司债权人的补充赔偿请求。
“已经承担”及请求同一性须查明，部分履行或只有判决时不预设答案。 -/
@[legal_model] structure Demand where
  shareholder : FactStatus
  nonperformance : FactStatus
  incompletePerformance : FactStatus
  uncollectiblePart : FactStatus
  priorLiabilityBorne : FactStatus
  otherCreditor : FactStatus
  sameRequest : FactStatus

/-- 同一请求的两项判断。重复限制未成立时仍须核对其他要件。 -/
@[legal_model] structure DemandDecision where
  repeatBar : FactStatus
  support : FactStatus

@[legal_model] def assessDemand : LegalModel (Demand → DemandDecision) :=
  LegalModel.literal
    ⟨⟨.pending "company_law_interp3" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（三）",
      "2020-12-23", .ordinary 13, "2"⟩,
      "公司债权人请求未履行或者未全面履行出资义务的股东在未出资本息范围内对公司债务不能清偿的部分承担补充赔偿责任的，人民法院应予支持；未履行或者未全面履行出资义务的股东已经承担上述责任，其他债权人提出相同请求的，人民法院不予支持。"⟩
    "对未履行或未全面履行出资义务的股东，在双重上限内支持请求。该股东已承担上述责任后，其他债权人的相同请求不予支持。"
    "限公司债权人就不能清偿部分请求补充赔偿；股东身份不得单凭登记推定。前次承担指该出资瑕疵股东承担本款责任。"
    (fun d =>
      let bar := FactStatus.all [d.priorLiabilityBorne, d.otherCreditor, d.sameRequest]
      { repeatBar := bar
        support := .all [d.shareholder, d.nonperformance.or d.incompletePerformance,
          d.uncollectiblePart, bar.not] })

/-- 金额均为以分为单位的已核定数额。只计算法定上限，未核定时不以零补入。 -/
@[legal_model] def ceilingFen : LegalModel (Nat → Nat → Nat → Nat) :=
  LegalModel.literal assessDemand.reading.source
    "补充赔偿同时受不能清偿部分与未出资本息限制。"
    "依次输入公司债务不能清偿额、未出资本金及相应利息，不推算利率、期间或实际判给额。"
    (fun debtFen principalFen interestFen => min debtFen (principalFen + interestFen))

theorem repeat_bar_states (d : Demand) :
    (assessDemand.expected d).repeatBar = joint [d.priorLiabilityBorne, d.otherCreditor, d.sameRequest] :=
  joint_spec _

theorem support_states (d : Demand) :
    (assessDemand.expected d).support = joint [d.shareholder,
      (joint [d.nonperformance.not, d.incompletePerformance.not]).not,
      d.uncollectiblePart, (joint [d.priorLiabilityBorne, d.otherCreditor, d.sameRequest]).not] := by
  have h : d.nonperformance.or d.incompletePerformance =
      (joint [d.nonperformance.not, d.incompletePerformance.not]).not := by
    cases d.nonperformance <;> cases d.incompletePerformance <;> decide
  rw [← h, ← repeat_bar_states]
  exact joint_spec _

theorem repeat_blocks (s n i u : FactStatus) :
    (assessDemand.expected ⟨s,n,i,u,.established,.established,.established⟩).support = .negated := by
  apply (FactStatus.all_eq_negated_iff _).2
  refine ⟨.negated, ?_, rfl⟩
  exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

theorem within_ceiling_iff (debtFen principalFen interestFen amountFen : Nat) :
    amountFen ≤ ceilingFen.expected debtFen principalFen interestFen ↔
      amountFen ≤ debtFen ∧ amountFen ≤ principalFen + interestFen := by
  change amountFen ≤ min debtFen (principalFen + interestFen) ↔ _
  omega

theorem ceiling_positive_iff (d p i : Nat) :
    0 < ceilingFen.expected d p i ↔ 0 < d ∧ (0 < p ∨ 0 < i) := by
  change 0 < min d (p + i) ↔ _
  omega

theorem extra_cent_exceeds_limit (d p i : Nat) :
    let nextFen := ceilingFen.expected d p i + 1
    d < nextFen ∨ p + i < nextFen := by
  change d < min d (p + i) + 1 ∨ p + i < min d (p + i) + 1
  omega

/-- 第二十六条第一款。争点仅是名义抗辩能否对抗本款请求。 -/
@[legal_model] def rejectDefense : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.pending "company_law_interp3" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（三）",
      "2020-12-23", .ordinary 26, "1"⟩,
      "公司债权人以登记于公司登记机关的股东未履行出资义务为由，请求其对公司债务不能清偿的部分在未出资本息范围内承担补充赔偿责任，股东以其仅为名义股东而非实际出资人为由进行抗辩的，人民法院不予支持。"⟩
    "对登记股东仅为名义股东而非实际出资人的抗辩不予支持。"
    "公司债权人以未履行出资义务为由提出本款限定范围的请求；不由提出抗辩反推欠缴。"
    (fun registered creditorDemand nomineePlea => .all [registered, creditorDemand, nomineePlea])

@[legal_model] def recourse : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.pending "company_law_interp3" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（三）",
      "2020-12-23", .ordinary 26, "2"⟩,
      "名义股东根据前款规定承担赔偿责任后，向实际出资人追偿的，人民法院应予支持。"⟩
    "名义股东按前款承担赔偿责任后向实际出资人追偿，应予支持。"
    "以追偿时为观察点，前款责任是否已经承担独立查明，不等同于抗辩被驳回。"
    (fun nominee borneBeforeClaim againstInvestor => .all [nominee, borneBeforeClaim, againstInvestor])
    (supporting := [⟨rejectDefense.reading.source, .relatedProvision, "限定已承担责任的种类"⟩])

theorem defense_states (registered demand plea : FactStatus) :
    rejectDefense.expected registered demand plea = joint [registered, demand, plea] :=
  joint_spec _

theorem recourse_states (nominee borneBeforeClaim againstInvestor : FactStatus) :
    recourse.expected nominee borneBeforeClaim againstInvestor =
      joint [nominee, borneBeforeClaim, againstInvestor] := joint_spec _

theorem rejected_plea_insufficient (d : Demand) (h : d.uncollectiblePart = .negated) :
    rejectDefense.expected .established .established .established = .established ∧
    (assessDemand.expected d).support = .negated ∧
    recourse.expected .established .undetermined .established = .undetermined := by
  refine ⟨rfl, ?_, rfl⟩
  rw [support_states, h]
  simp [joint]

/-- 第二十八条。责任主体是冒名登记行为人，责任内容另核。 -/
@[legal_model] def actorLiable : LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.pending "company_law_interp3" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（三）",
      "2020-12-23", .ordinary 28, "1"⟩,
      "冒用他人名义出资并将该他人作为股东在公司登记机关登记的，冒名登记行为人应当承担相应责任；公司、其他股东或者公司债权人以未履行出资义务为由，请求被冒名登记为股东的承担补足出资责任或者对公司债务不能清偿部分的赔偿责任的，人民法院不予支持。"⟩
    "冒名出资并将该他人登记为股东的行为人承担相应责任。"
    "冒用须核实，登记本身不足以证明冒用。"
    (fun misuse registered => .all [misuse, registered])

@[legal_model] structure VictimClaim where
  misuse : FactStatus
  registered : FactStatus
  company : FactStatus
  fellowShareholder : FactStatus
  creditor : FactStatus
  allegesNonperformance : FactStatus
  contributionTopUp : FactStatus
  shortfallDamages : FactStatus

@[legal_model] def rejectAgainstVictim : LegalModel (VictimClaim → FactStatus) :=
  LegalModel.literal actorLiable.reading.source
    "对被冒名人，列明的三类主体以未履行出资义务为由提出两类请求之一，不予支持。"
    "赔偿限于公司债务不能清偿部分；只判断针对登记在册的该他人的请求。"
    (fun v => .all [v.misuse, v.registered, .any [v.company, v.fellowShareholder, v.creditor],
      v.allegesNonperformance, v.contributionTopUp.or v.shortfallDamages])

theorem actor_states (misuse registered : FactStatus) :
    actorLiable.expected misuse registered = joint [misuse, registered] := joint_spec _

theorem victim_states (v : VictimClaim) :
    rejectAgainstVictim.expected v = joint [v.misuse, v.registered,
      (joint [v.company.not, v.fellowShareholder.not, v.creditor.not]).not,
      v.allegesNonperformance, (joint [v.contributionTopUp.not, v.shortfallDamages.not]).not] := by
  have hc : FactStatus.any [v.company, v.fellowShareholder, v.creditor] =
      (joint [v.company.not, v.fellowShareholder.not, v.creditor.not]).not := by
    cases v.company <;> cases v.fellowShareholder <;> cases v.creditor <;> decide
  have hr : v.contributionTopUp.or v.shortfallDamages =
      (joint [v.contributionTopUp.not, v.shortfallDamages.not]).not := by
    cases v.contributionTopUp <;> cases v.shortfallDamages <;> decide
  rw [← hc, ← hr]
  exact joint_spec _

theorem registration_alone_fails (m : FactStatus) (h : m ≠ .established) :
    rejectAgainstVictim.expected ⟨m,.established,.negated,.negated,.established,
      .established,.negated,.established⟩ ≠ FactStatus.established := by
  cases m <;> first | contradiction | decide

/-- 同一类债权请求，比较真实欠缴与被冒名两组独立事实。
未全面履行已经查明时，不必再把完全未履行的待核状态改成否定。 -/
theorem creditor_contrast (totalFailure other same fellow topUp : FactStatus) :
    (assessDemand.expected ⟨.established, totalFailure, .established, .established,
      .negated, other, same⟩).support = .established ∧
    actorLiable.expected .established .established = .established ∧
    rejectAgainstVictim.expected ⟨.established, .established, .negated, fellow,
      .established, .established, topUp, .established⟩ = .established := by
  refine ⟨?_, rfl, ?_⟩
  · cases totalFailure <;> rfl
  · cases fellow <;> cases topUp <;> rfl

end CnLaw.Semantics.CompanyLaw.InterpretationIII
