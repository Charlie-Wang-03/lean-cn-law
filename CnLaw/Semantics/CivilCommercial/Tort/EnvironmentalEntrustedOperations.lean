import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 《最高人民法院关于审理生态环境侵权责任纠纷案件适用法律若干问题的解释》
法释〔2023〕5号，自2023年9月1日施行；法释〔2026〕16号修改决定
2026年7月27日通过、8月15日施行。采用修正后第12、13条；适用时间和因果另核。
https://www.court.gov.cn/zixun/xiangqing/508041.html -/
namespace CnLaw.Semantics.Tort.EnvironmentalEntrustedOperations
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  owned : FactStatus
  entrusted : FactStatus
  harmDuringContract : FactStatus
  victimRequest : FactStatus
  performedArt12 : FactStatus
  fault : FactStatus
  recourseRequest : FactStatus
  instruction : FactStatus
  followed : FactStatus
  illegalDirectedDischarge : FactStatus
  obviousDefect : FactStatus
  deliveredForOperation : FactStatus
  illegalFacilityDischarge : FactStatus
  unreasonablePrice : FactStatus
  deliveredForDisposal : FactStatus
  illegalDisposalDischarge : FactStatus
  otherJointGround : FactStatus
  jointPrerequisites : FactStatus

@[legal_model] structure Outcomes where
  victimSupport : FactStatus
  recourseSupport : FactStatus
  jointLiability : FactStatus
  deriving DecidableEq, Repr

/-- 各事实由外部认定；第13条共同侵权与因果等共同前提是演绎假设。 -/
@[legal_model] def assess : LegalModel (Facts → Outcomes) :=
  ⟨{ source := { provision := ⟨.registered "ecological_tort_interp", "2026-07-27", .ordinary 12, "1"⟩
                 quotation := "排污单位将所属的环保设施委托第三方治理机构运营，第三方治理机构在合同履行过程中污染环境造成他人损害，被侵权人请求排污单位承担侵权责任的，人民法院应予支持。" }
     methods := [.literal]
     conclusion := "分别判断被侵权人请求、承担责任后的追偿和共同侵权连带责任。"
     scopeNote := "否定输出仅指本模型条件不成立，不排除其他责任；数额和时际适用另核。"
     supporting := [
       { source := { provision := ⟨.registered "ecological_tort_interp", "2026-07-27", .ordinary 12, "2"⟩
                     quotation := "排污单位依照前款规定承担责任后向有过错的第三方治理机构追偿的，人民法院应予支持。" }
         role := .relatedProvision, scopeNote := "依前款承担责任后的追偿。" },
       { source := { provision := ⟨.registered "ecological_tort_interp", "2026-07-27", .ordinary 13, "0"⟩
                     quotation := "存在下列情形之一的，排污单位与第三方治理机构应当根据民法典第一千一百六十八条的规定承担连带责任：" }
         role := .relatedProvision, scopeNote := "共同前提另核。" },
       { source := { provision := ⟨.registered "ecological_tort_interp", "2026-07-27", .ordinary 13, "1.1"⟩
                     quotation := "第三方治理机构按照排污单位的指示，违反污染防治相关规定排放污染物的；" }
         role := .relatedProvision, scopeNote := "第一项。" },
       { source := { provision := ⟨.registered "ecological_tort_interp", "2026-07-27", .ordinary 13, "1.2"⟩
                     quotation := "排污单位将明显存在缺陷的环保设施交由第三方治理机构运营，第三方治理机构利用该设施违反污染防治相关规定排放污染物的；" }
         role := .relatedProvision, scopeNote := "第二项。" },
       { source := { provision := ⟨.registered "ecological_tort_interp", "2026-07-27", .ordinary 13, "1.3"⟩
                     quotation := "排污单位以明显不合理的价格将污染物交由第三方治理机构处置，第三方治理机构违反污染防治相关规定排放污染物的；" }
         role := .relatedProvision, scopeNote := "第三项不以设施运营为必要条件。" },
       { source := { provision := ⟨.registered "ecological_tort_interp", "2026-07-27", .ordinary 13, "1.4"⟩
                     quotation := "其他应当承担连带责任的情形。" }
         role := .relatedProvision, scopeNote := "开放兜底须依法律认定。" }]
     assumptions := ["共同侵权、因果等共同前提由外部核定；待核不等于否定。"]
     externalFacts := ["设施归属、委托、合同履行中污染致损、请求、前款责任履行、过错和各项违法排放。"] },
   fun f =>
     ⟨((f.owned.and f.entrusted).and f.harmDuringContract).and f.victimRequest,
      (f.performedArt12.and f.fault).and f.recourseRequest,
      f.jointPrerequisites.and
        (((f.instruction.and f.followed).and f.illegalDirectedDischarge).or
          (((f.obviousDefect.and f.deliveredForOperation).and f.illegalFacilityDischarge).or
            (((f.unreasonablePrice.and f.deliveredForDisposal).and f.illegalDisposalDischarge).or f.otherJointGround)))⟩⟩

theorem outcome_exact (f : Facts) :
    assess.expected f =
      ⟨((f.owned.and f.entrusted).and f.harmDuringContract).and f.victimRequest,
       (f.performedArt12.and f.fault).and f.recourseRequest,
       f.jointPrerequisites.and
        (((f.instruction.and f.followed).and f.illegalDirectedDischarge).or
         (((f.obviousDefect.and f.deliveredForOperation).and f.illegalFacilityDischarge).or
          (((f.unreasonablePrice.and f.deliveredForDisposal).and f.illegalDisposalDischarge).or f.otherJointGround)))⟩ := by rfl

theorem victim_iff (f : Facts) :
    (assess.expected f).victimSupport = .established ↔
      f.owned = .established ∧ f.entrusted = .established ∧
      f.harmDuringContract = .established ∧ f.victimRequest = .established := by
  simp only [assess, FactStatus.and_eq_established_iff, and_assoc]

theorem recourse_iff (f : Facts) :
    (assess.expected f).recourseSupport = .established ↔
      f.performedArt12 = .established ∧ f.fault = .established ∧ f.recourseRequest = .established := by
  simp only [assess, FactStatus.and_eq_established_iff, and_assoc]

theorem joint_iff (f : Facts) :
    (assess.expected f).jointLiability = .established ↔
      f.jointPrerequisites = .established ∧
       ((f.instruction = .established ∧ f.followed = .established ∧ f.illegalDirectedDischarge = .established) ∨
        (f.obviousDefect = .established ∧ f.deliveredForOperation = .established ∧ f.illegalFacilityDischarge = .established) ∨
        (f.unreasonablePrice = .established ∧ f.deliveredForDisposal = .established ∧ f.illegalDisposalDischarge = .established) ∨
        f.otherJointGround = .established) := by
  simp only [assess, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff, and_assoc]

theorem locations :
    (assess.reading.source :: assess.supporting).map (fun s => (s.provision.law, s.provision.edition, s.provision.article, s.provision.paragraph)) =
      [(.registered "ecological_tort_interp", "2026-07-27", .ordinary 12, "1"),
       (.registered "ecological_tort_interp", "2026-07-27", .ordinary 12, "2"),
       (.registered "ecological_tort_interp", "2026-07-27", .ordinary 13, "0"),
       (.registered "ecological_tort_interp", "2026-07-27", .ordinary 13, "1.1"),
       (.registered "ecological_tort_interp", "2026-07-27", .ordinary 13, "1.2"),
       (.registered "ecological_tort_interp", "2026-07-27", .ordinary 13, "1.3"),
       (.registered "ecological_tort_interp", "2026-07-27", .ordinary 13, "1.4")] := by decide

theorem disposal_without_facility :
    let excluded : Facts := ⟨.negated, .negated, .negated, .negated, .negated, .negated,
      .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated,
      .negated, .negated, .negated, .established⟩
    (assess.expected { excluded with unreasonablePrice := .established, deliveredForDisposal := .established, illegalDisposalDischarge := .established }).jointLiability = .established := by rfl

theorem open_ground_pending :
    let excluded : Facts := ⟨.negated, .negated, .negated, .negated, .negated, .negated,
      .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated,
      .negated, .negated, .negated, .established⟩
    (assess.expected { excluded with otherJointGround := .undetermined }).jointLiability = .undetermined := by rfl

theorem defect_pending :
    let excluded : Facts := ⟨.negated, .negated, .negated, .negated, .negated, .negated,
      .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated,
      .negated, .negated, .negated, .established⟩
    (assess.expected { excluded with obviousDefect := .undetermined, deliveredForOperation := .established, illegalFacilityDischarge := .established }).jointLiability = .undetermined := by rfl

theorem no_discharge_no_branch :
    let excluded : Facts := ⟨.negated, .negated, .negated, .negated, .negated, .negated,
      .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated,
      .negated, .negated, .negated, .established⟩
    (assess.expected { excluded with obviousDefect := .established, deliveredForOperation := .established }).jointLiability = .negated := by rfl

theorem both_and_pending_recourse :
    let excluded : Facts := ⟨.negated, .negated, .negated, .negated, .negated, .negated,
      .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated,
      .negated, .negated, .negated, .established⟩
    assess.expected { excluded with owned := .established, entrusted := .established, harmDuringContract := .established, victimRequest := .established, performedArt12 := .established, fault := .undetermined, recourseRequest := .established, instruction := .established, followed := .established, illegalDirectedDischarge := .established } =
      ⟨.established, .undetermined, .established⟩ := by rfl

theorem no_performance_no_recourse :
    let excluded : Facts := ⟨.negated, .negated, .negated, .negated, .negated, .negated,
      .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated,
      .negated, .negated, .negated, .established⟩
    (assess.expected { excluded with fault := .established, recourseRequest := .established }).recourseSupport = .negated := by rfl

end CnLaw.Semantics.Tort.EnvironmentalEntrustedOperations
