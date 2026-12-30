import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 受托人报酬、责任与垫付款的优先受偿
《中华人民共和国信托法》第35至37条，2001年4月28日公布，2001年10月1日起施行。
https://www.shanghai.gov.cn/nw4198/20200813/0001-4198_206.html

第22条第1款仅支持第36条的补救读法。第35至37条逐句投影见文末。
限存续中的普通信托，按同一信托、同一受托人核对。报酬依据、请求禁令和某笔垫付款的归属分别判断。
第36条的补救须对应本次核查的事由，第37条的归责则只查本笔负担的成因。
-/

namespace CnLaw.Semantics.Trust.Compensation
open CnLaw CnLaw.Organization

/-- 第35条。补充约定只计在原文件未作约定时经各方协商达成的有效约定。
第二项输入不包括单方要约。 -/
@[legal_model] def feeBasis : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_016", "2001-04-28"⟩ 35 "1"
       "受托人有权依照信托文件的约定取得报酬。信托文件未作事先约定的，经信托当事人协商同意，可以作出补充约定；未作事先约定和补充约定的，不得收取报酬。"
     methods := [.literal]
     conclusion := "原文件约定或依法补充约定给付报酬，才有报酬依据。"
     scopeNote := "限正面约定给付的依据，排除无偿约定、约定效力争议及金额计算。"
     externalFacts := ["原文件是否约定给付、是否已按本款有效补充约定给付。"] },
   fun original supplement => original.or supplement⟩

theorem art35_basis (o s : FactStatus) :
    (feeBasis.expected o s = .established ↔ o = .established ∨ s = .established) ∧
    (feeBasis.expected o s = .negated ↔ o = .negated ∧ s = .negated) :=
  ⟨FactStatus.or_eq_established_iff _ _, FactStatus.or_eq_negated_iff _ _⟩

/-- 对既有约定的调整合意与补充约定分别核查。 -/
@[legal_model] def feeAdjustment : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_016", "2001-04-28"⟩ 35 "2"
       "约定的报酬经信托当事人协商同意，可以增减其数额。"
     supporting := [⟨feeBasis.reading.source, .relatedProvision, "先确定是否有约定报酬。"⟩]
     methods := [.literal, .systematic]
     conclusion := "已有约定报酬并经信托当事人协商同意，才可按第二款增减。"
     scopeNote := "只判断是否可以调整，不推定调整已经执行。"
     externalFacts := ["两种报酬约定与本次调整的协商同意。"] },
   fun original supplement consent => (feeBasis.expected original supplement).and consent⟩

theorem art35_adjustment (o s c : FactStatus) :
    (feeAdjustment.expected o s c = .established ↔
      (o = .established ∨ s = .established) ∧ c = .established) ∧
    (feeAdjustment.expected o s c = .negated ↔
      (o = .negated ∧ s = .negated) ∨ c = .negated) := by
  simp [feeAdjustment, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    (art35_basis o s).1, (art35_basis o s).2]

/-- 第36条。分列违反目的的处分、两种有因果联系的损失及对应的两种补救。 -/
@[legal_model] structure Incident where
  contraryDisposal : FactStatus
  lossByBreach : FactStatus
  lossByMishandling : FactStatus
  restored : FactStatus
  compensated : FactStatus

@[legal_model] def requestBar : LegalModel (Incident → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_016", "2001-04-28"⟩ 36 "1"
       "受托人违反信托目的处分信托财产或者因违背管理职责、处理信托事务不当致使信托财产受到损失的，在未恢复信托财产的原状或者未予赔偿前，不得请求给付报酬。"
     supporting := [⟨.inEdition ⟨"cn_03_016", "2001-04-28"⟩ 22 "1"
       "并有权要求受托人恢复信托财产的原状或者予以赔偿", .relatedProvision,
       "结合委托人的救济选择，恢复原状和赔偿按两种补救方式处理。"⟩]
     methods := [.literal, .systematic]
     conclusion := "违反目的处分，或因违背管理职责、处理不当导致财产损失，在相应补救完成前不得请求给付。"
     scopeNote := "一次核对同一事由。恢复或赔偿指该事由已获完整补救，部分履行不作完成处理。"
     externalFacts := ["处分是否违反信托目的、两类行为各自造成的损失、对应补救是否完成。"] },
   fun x =>
     let ground := x.contraryDisposal.or (x.lossByBreach.or x.lossByMishandling)
     ground.and (x.restored.or x.compensated).not⟩

theorem art36_bar (x : Incident) :
    (requestBar.expected x = .established ↔
      (x.contraryDisposal = .established ∨ x.lossByBreach = .established ∨
       x.lossByMishandling = .established) ∧ x.restored = .negated ∧ x.compensated = .negated) ∧
    (requestBar.expected x = .negated ↔
      (x.contraryDisposal = .negated ∧ x.lossByBreach = .negated ∧ x.lossByMishandling = .negated) ∨
       x.restored = .established ∨ x.compensated = .established) := by
  simp [requestBar, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

/-- 对同一报酬同时核对第35条的依据与第36条的限制。 -/
@[legal_model] def feeRequest : LegalModel (FactStatus → FactStatus → Incident → FactStatus) :=
  ⟨{ source := requestBar.reading.source
     supporting := [⟨feeBasis.reading.source, .relatedProvision, "解除禁令不创设报酬依据。"⟩]
     methods := [.systematic]
     conclusion := "有约定依据且本次事由不阻却请求时，通过两条的合并核查。"
     scopeNote := "不推定已届支付期，不处理其他事由、特别监管要求或终止后的权利行使。"
     externalFacts := ["本笔报酬的约定及同一事由的处分、损失和补救事实。"] },
   fun o s x => (feeBasis.expected o s).and (requestBar.expected x).not⟩

theorem art36_request (o s : FactStatus) (x : Incident) :
    (feeRequest.expected o s x = .established ↔
      (o = .established ∨ s = .established) ∧
      ((x.contraryDisposal = .negated ∧ x.lossByBreach = .negated ∧ x.lossByMishandling = .negated) ∨
       x.restored = .established ∨ x.compensated = .established)) ∧
    (feeRequest.expected o s x = .negated ↔
      (o = .negated ∧ s = .negated) ∨
      (x.contraryDisposal = .established ∨ x.lossByBreach = .established ∨
       x.lossByMishandling = .established) ∧ x.restored = .negated ∧ x.compensated = .negated) := by
  simp [feeRequest, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff,
    (art35_basis o s).1, (art35_basis o s).2, (art36_bar x).1, (art36_bar x).2]

/-- 第37条。单笔费用、对外债务与受托人自己的损失已经分类，不能重复列支。 -/
@[legal_model, legal_non_action] inductive Charge where
  | expense | thirdPartyDebt | ownLoss
  deriving DecidableEq, Repr

@[legal_model] def charges : LegalModel (List Charge) :=
  ⟨{ source := .inEdition ⟨"cn_03_016", "2001-04-28"⟩ 37 "1"
       "受托人因处理信托事务所支出的费用、对第三人所负债务，以信托财产承担。受托人以其固有财产先行支付的，对信托财产享有优先受偿的权利。"
     supporting := [⟨.inEdition ⟨"cn_03_016", "2001-04-28"⟩ 37 "2"
       "受托人违背管理职责或者处理信托事务不当对第三人所负债务或者自己所受到的损失，以其固有财产承担。",
       .relatedProvision, "第二款另列对外债务的例外及自己的损失。"⟩]
     methods := [.literal]
     conclusion := "两款均提及对外债务，另分别列出费用和受托人自己的损失。"
     scopeNote := "费用和第三人债务须先核实源于处理本信托事务。私人借款不属于本分类。" },
   [.expense, .thirdPartyDebt, .ownLoss]⟩

@[legal_model] def chargeTerms : LegalModel.EnumerationMapping charges :=
  { entries := [("费用", [.expense]), ("对第三人所负债务", [.thirdPartyDebt]),
      ("自己所受到的损失", [.ownLoss])] }

@[legal_model] structure Incidence where
  trustProperty : FactStatus
  personalProperty : FactStatus
  preferentialRecovery : FactStatus
  deriving DecidableEq, Repr

/-- 依次返回第一款信托财产负担、第二款固有财产负担、第一款垫付优先受偿。
两项归责输入对应本笔债务或损失，不可直接沿用第36条的损失。 -/
@[legal_model] def allocation :
    LegalModel (Charge → FactStatus → FactStatus → FactStatus → Incidence) :=
  ⟨{ source := charges.reading.source
     supporting := charges.reading.supporting
     methods := [.literal, .systematic]
     conclusion := "违背管理职责或处理不当所致的对外债务由固有财产承担。只有第一款负担且已用固有财产先付才享有本条优先受偿。"
     scopeNote := "否定只表示本款依据不成立。对自身损失不由第二款的否定反推信托财产承担。"
     externalFacts := ["本笔性质、违背管理职责或处理不当与之有无因果关系、固有财产是否先付。"] },
   fun kind breach mishandling advanced =>
     let fault := breach.or mishandling
     match kind with
     | .expense => ⟨.established, .negated, advanced⟩
     | .thirdPartyDebt => ⟨fault.not, fault, fault.not.and advanced⟩
     | .ownLoss => ⟨.negated, fault, .negated⟩⟩

theorem art37_expense (b m a : FactStatus) :
    allocation.expected .expense b m a = ⟨.established, .negated, a⟩ := by rfl

theorem art37_own_loss (b m a : FactStatus) :
    allocation.expected .ownLoss b m a = ⟨.negated, (b.not.and m.not).not, .negated⟩ := by
  cases b <;> cases m <;> rfl

theorem art37_debt (b m a : FactStatus) :
    allocation.expected .thirdPartyDebt b m a =
      ⟨b.not.and m.not, b.or m, a.and (b.not.and m.not)⟩ := by
  cases b <;> cases m <;> cases a <;> rfl

theorem art37_priority (k : Charge) (b m a : FactStatus) :
    let d := allocation.expected k b m a
    (d.preferentialRecovery = .established ↔ d.trustProperty = .established ∧ a = .established) ∧
    (d.preferentialRecovery = .negated ↔ d.trustProperty = .negated ∨ a = .negated) := by
  cases k <;> simp [allocation, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 报酬即便暂时不能请求，一笔另行垫付的正常费用仍有其独立依据。 -/
theorem art37_separate_advance :
    feeRequest.expected .negated .established
      ⟨.negated, .established, .negated, .negated, .negated⟩ = .negated ∧
    (allocation.expected .expense .negated .negated .established).preferentialRecovery =
      .established ∧
    allocation.expected .thirdPartyDebt .undetermined .negated .established =
      ⟨.undetermined, .undetermined, .undetermined⟩ := by decide

/-- 第35条两款与第36条区分的报酬依据、许可和限制。许可本身不证明已经订约。 -/
@[legal_model, legal_non_action] inductive FeeRule where
  | instrument | supplement | collectionBar | adjustment | demandBar
  deriving DecidableEq, Repr

@[legal_model] def agreedFee : LegalModel (List FeeRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_016", "2001-04-28"⟩ 35 "1"
    "受托人有权依照信托文件的约定取得报酬。").literalModel
    "文件约定是取得报酬的依据。" "仅对应 feeBasis 的原约定，不判断请求时点。" [.instrument]

@[legal_model] def agreedFeeTerms : LegalModel.EnumerationMapping agreedFee :=
  agreedFee.mapSingleExplicit
    "受托人有权依照信托文件的约定取得报酬。" [.instrument]

@[norm_projection] def agreedFeeProjection : LegalModel.EnumerationProjection agreedFee :=
  agreedFeeTerms.statement .right "受托人"
    (agreedFeeTerms.decodeExact "有权依照信托文件的约定取得报酬" agreedFee.quotation)

@[legal_model] def supplementRule : LegalModel (List FeeRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_016", "2001-04-28"⟩ 35 "1"
    "信托文件未作事先约定的，经信托当事人协商同意，可以作出补充约定；").literalModel
    "文件未约定时，信托当事人协商同意可补约。" "只判断补约许可。" [.supplement]

@[legal_model] def supplementTerms : LegalModel.EnumerationMapping supplementRule :=
  supplementRule.mapSingleExplicit
    "信托文件未作事先约定的，经信托当事人协商同意，可以作出补充约定；" [.supplement]

@[norm_projection] def supplementProjection : LegalModel.EnumerationProjection supplementRule :=
  supplementTerms.statement .permission "信托当事人"
    (supplementTerms.decodeExact "可以作出补充约定" supplementRule.quotation)
    (prerequisites := ["信托文件未作事先约定", "经信托当事人协商同意"])

/-- 原文件是否已有约定与对补约的合意均须另核。无偿约定不得当作文件沉默。 -/
@[legal_model] def maySupplement : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := supplementRule.reading.source
     methods := [.literal]
     conclusion := "未作事先约定和协商同意须同时具备。"
     scopeNote := "仅限第35条第1款的补充约定，不推定已达成有效给付约定。"
     externalFacts := ["信托文件是否已有报酬安排、信托当事人是否协商同意补约。"] },
   fun prior consent => prior.not.and consent⟩

theorem art35_supplement (prior consent : FactStatus) :
    (maySupplement.expected prior consent = .established ↔
      prior = .negated ∧ consent = .established) ∧
    (maySupplement.expected prior consent = .negated ↔
      prior = .established ∨ consent = .negated) := by
  simp [maySupplement, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

@[legal_model] def collectionRestriction : LegalModel (List FeeRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_016", "2001-04-28"⟩ 35 "1"
    "未作事先约定和补充约定的，不得收取报酬。").literalModel
    "两种约定均无时禁止收取。" "对应 feeBasis 的否定，约定待核不得径作不存在。" [.collectionBar]

@[legal_model] def collectionTerms : LegalModel.EnumerationMapping collectionRestriction :=
  collectionRestriction.mapSingleExplicit
    "未作事先约定和补充约定的，不得收取报酬。" [.collectionBar]

@[norm_projection] def collectionProjection : LegalModel.EnumerationProjection collectionRestriction :=
  collectionTerms.statement .prohibition "受托人"
    (collectionTerms.decodeExact "不得收取报酬" collectionRestriction.quotation)
    (prerequisites := ["未作事先约定和补充约定"])

@[legal_model] def adjustmentRule : LegalModel (List FeeRule) :=
  feeAdjustment.reading.source.literalModel
    "约定报酬经协商同意可增减。" "以已有报酬为对象，另核本次调整的合意。" [.adjustment]

@[legal_model] def adjustmentTerms : LegalModel.EnumerationMapping adjustmentRule :=
  adjustmentRule.mapSingleExplicit
    "约定的报酬经信托当事人协商同意，可以增减其数额。" [.adjustment]

@[norm_projection] def adjustmentProjection : LegalModel.EnumerationProjection adjustmentRule :=
  adjustmentTerms.statement .permission "信托当事人"
    (adjustmentTerms.decodeExact "可以增减其数额" adjustmentRule.quotation)
    (prerequisites := ["约定的报酬经信托当事人协商同意"])

@[legal_model] def demandRestriction : LegalModel (List FeeRule) :=
  requestBar.reading.source.literalModel
    "特定事由未补救前禁止请求给付。" "保留原句两处或者，补救关系的体系读法见 requestBar。" [.demandBar]

@[legal_model] def demandTerms : LegalModel.EnumerationMapping demandRestriction :=
  demandRestriction.mapSingleExplicit
    "受托人违反信托目的处分信托财产或者因违背管理职责、处理信托事务不当致使信托财产受到损失的，在未恢复信托财产的原状或者未予赔偿前，不得请求给付报酬。" [.demandBar]

@[norm_projection] def demandProjection : LegalModel.EnumerationProjection demandRestriction :=
  demandTerms.statement .prohibition "受托人"
    (demandTerms.decodeExact "不得请求给付报酬" demandRestriction.quotation)
    (prerequisites := ["违反信托目的处分信托财产或者因违背管理职责、处理信托事务不当致使信托财产受到损失",
      "未恢复信托财产的原状或者未予赔偿"])

/-- 第37条的承担关系沿用抽取的义务类别，不要求受托人先行垫付。 -/
@[legal_model] def trustCharges : LegalModel (List Charge) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_016", "2001-04-28"⟩ 37 "1"
    "受托人因处理信托事务所支出的费用、对第三人所负债务，以信托财产承担。").literalModel
    "信托财产负担事务费用与对外债务。" "债务另查第二款归责。" [.expense, .thirdPartyDebt]

@[legal_model] def trustTerms : LegalModel.EnumerationMapping trustCharges :=
  trustCharges.mapSingleExplicit
    "受托人因处理信托事务所支出的费用、对第三人所负债务，以信托财产承担。" [.expense, .thirdPartyDebt]

@[norm_projection] def trustProjection : LegalModel.EnumerationProjection trustCharges :=
  trustTerms.statement .duty "受托人"
    (trustTerms.decodeExact "因处理信托事务所支出的费用、对第三人所负债务，以信托财产承担" trustCharges.quotation)
    (prerequisites := ["受托人处理信托事务"])

@[legal_model] def advances : LegalModel (List Charge) :=
  ⟨{ source := .inEdition ⟨"cn_03_016", "2001-04-28"⟩ 37 "1"
       "受托人以其固有财产先行支付的，对信托财产享有优先受偿的权利。"
     supporting := [⟨trustCharges.reading.source, .relatedProvision, "先行支付的对象承接本款前句。"⟩]
     methods := [.literal, .systematic]
     conclusion := "对本款费用、第三人债务先付可享优先权。"
     scopeNote := "只列可能垫付的类别。实际归属、先付和优先权由 allocation 逐笔判断。" },
   trustCharges.expected⟩

@[legal_model] def advanceTerms : LegalModel.EnumerationMapping advances :=
  advances.mapSingleExplicit
    "受托人以其固有财产先行支付的，对信托财产享有优先受偿的权利。" [.expense, .thirdPartyDebt]

@[norm_projection] def advanceProjection : LegalModel.EnumerationProjection advances :=
  advanceTerms.statement .right "受托人"
    (advanceTerms.decodeExact "对信托财产享有优先受偿的权利" advances.quotation)
    (prerequisites := ["受托人以其固有财产先行支付"])

@[legal_model] def personalCharges : LegalModel (List Charge) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_016", "2001-04-28"⟩ 37 "2"
    "受托人违背管理职责或者处理信托事务不当对第三人所负债务或者自己所受到的损失，以其固有财产承担。").literalModel
    "归责成立时由固有财产承担对外债务或自身损失。" "因果关系限本笔。" [.thirdPartyDebt, .ownLoss]

@[legal_model] def personalTerms : LegalModel.EnumerationMapping personalCharges :=
  personalCharges.mapSingleExplicit
    "受托人违背管理职责或者处理信托事务不当对第三人所负债务或者自己所受到的损失，以其固有财产承担。" [.thirdPartyDebt, .ownLoss]

@[norm_projection] def personalProjection : LegalModel.EnumerationProjection personalCharges :=
  personalTerms.statement .duty "受托人"
    (personalTerms.decodeExact "对第三人所负债务或者自己所受到的损失，以其固有财产承担" personalCharges.quotation)
    (prerequisites := ["受托人违背管理职责或者处理信托事务不当"])

/-- 同一信托的另一事由已触发禁令且两种补救均未完成。对解出的两种负担分别代入
同一组假设作对照，不能把一笔款重复列支。b、m 只查本笔债务的成因，a 是固有财产先付。 -/
theorem art37_barred_fee_allocations (o s b m a : FactStatus) (x : Incident)
    (ground : x.contraryDisposal = .established ∨ x.lossByBreach = .established ∨
      x.lossByMishandling = .established)
    (hr : x.restored = .negated) (hc : x.compensated = .negated) :
    feeRequest.expected o s x = .negated ∧
    (advanceProjection.decode "对信托财产享有优先受偿的权利").map
      (fun kinds => kinds.map (fun k => allocation.expected k b m a)) =
      some [⟨.established, .negated, a⟩,
        ⟨b.not.and m.not, b.or m, a.and (b.not.and m.not)⟩] := by
  refine ⟨(art36_request o s x).2.mpr (.inr ⟨ground, hr, hc⟩), ?_⟩
  have decoded : advanceProjection.decode "对信托财产享有优先受偿的权利" =
      some [.expense, .thirdPartyDebt] := by decide
  rw [decoded]
  change some [allocation.expected .expense b m a, allocation.expected .thirdPartyDebt b m a] = _
  rw [art37_expense, art37_debt]

end CnLaw.Semantics.Trust.Compensation
