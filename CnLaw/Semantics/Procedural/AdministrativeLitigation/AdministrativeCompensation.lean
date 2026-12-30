import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2022〕10号，2021-12-06通过，2022-05-01施行。
本模型不认定事实、金额、因果作用或历史案件的适用。 -/
namespace CnLaw.Semantics.AdministrativeLitigation.AdministrativeCompensation
open CnLaw CnLaw.Organization

@[legal_model] structure EvidenceFacts where
  claimInjuryDuringRestriction : FactStatus
  deniesDamage : FactStatus
  deniesCausation : FactStatus

@[legal_model] structure FalseMaterialFacts where
  falseMaterialCausedUnlawfulAct : FactStatus
  actCausedDamage : FactStatus
  dueCare : FactStatus

@[legal_model] structure ThirdPartyFacts where
  thirdPartyCausedDamage : FactStatus
  insufficient : FactStatus
  unable : FactStatus
  missing : FactStatus
  failureOfDuty : FactStatus

@[legal_model] structure ValuationFacts where
  unlawfulActCausedPropertyDamage : FactStatus
  cannotReturnOrRestore : FactStatus
  priceUnascertainable : FactStatus
  priceInsufficient : FactStatus

@[legal_model] structure FloorFacts where
  unlawfulLandOrHouseTaking : FactStatus
  courtAwardsCompensation : FactStatus

@[legal_model] def evidenceDuty : LegalModel (EvidenceFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "admin-compensation-spc-2022" "最高人民法院关于审理行政赔偿案件若干问题的规定", "2021-12-06", .ordinary 12, "1"⟩
                 quotation := "原告主张其被限制人身自由期间受到身体伤害，被告否认相关损害事实或者损害与违法行政行为存在因果关系的，被告应当提供相应的证据证明。" }
     methods := [.literal]
     conclusion := "举证义务仅针对相应证据。"
     scopeNote := "只表达本条路径；否定不排除其他法律依据。"
     externalFacts := ["所有事实、因果关系及责任作用由外部认定。"] },
   fun f => f.claimInjuryDuringRestriction.and (f.deniesDamage.or f.deniesCausation)⟩

@[legal_model] def falseMaterialResponsibility : LegalModel (FalseMaterialFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "admin-compensation-spc-2022" "最高人民法院关于审理行政赔偿案件若干问题的规定", "2021-12-06", .ordinary 23, "1"⟩
                 quotation := "由于第三人提供虚假材料，导致行政机关作出的行政行为违法，造成公民、法人或者其他组织损害的，人民法院应当根据违法行政行为在损害发生和结果中的作用大小，确定行政机关承担相应的行政赔偿责任；行政机关已经尽到审慎审查义务的，不承担行政赔偿责任。" }
     methods := [.literal]
     conclusion := "依违法行政行为作用确定相应责任，作用和金额由外部认定。"
     scopeNote := "只表达本条路径；否定不排除其他法律依据。"
     externalFacts := ["所有事实、因果关系及责任作用由外部认定。"] },
   fun f => f.falseMaterialCausedUnlawfulAct.and (f.actCausedDamage.and f.dueCare.not)⟩

@[legal_model] def dueCareExclusion : LegalModel (FalseMaterialFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "admin-compensation-spc-2022" "最高人民法院关于审理行政赔偿案件若干问题的规定", "2021-12-06", .ordinary 23, "1"⟩
                 quotation := "由于第三人提供虚假材料，导致行政机关作出的行政行为违法，造成公民、法人或者其他组织损害的，人民法院应当根据违法行政行为在损害发生和结果中的作用大小，确定行政机关承担相应的行政赔偿责任；行政机关已经尽到审慎审查义务的，不承担行政赔偿责任。" }
     methods := [.literal]
     conclusion := "已尽审慎审查时本条不承担行政赔偿责任。"
     scopeNote := "只表达本条路径；否定不排除其他法律依据。"
     externalFacts := ["所有事实、因果关系及责任作用由外部认定。"] },
   fun f => f.falseMaterialCausedUnlawfulAct.and (f.actCausedDamage.and f.dueCare)⟩

@[legal_model] def thirdPartyLiability : LegalModel (ThirdPartyFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "admin-compensation-spc-2022" "最高人民法院关于审理行政赔偿案件若干问题的规定", "2021-12-06", .ordinary 24, "1"⟩
                 quotation := "由于第三人行为造成公民、法人或者其他组织损害的，应当由第三人依法承担侵权赔偿责任；第三人赔偿不足、无力承担赔偿责任或者下落不明，行政机关又未尽保护、监管、救助等法定义务的，人民法院应当根据行政机关未尽法定义务在损害发生和结果中的作用大小，确定其承担相应的行政赔偿责任。" }
     methods := [.literal]
     conclusion := "第三人依法承担侵权赔偿责任。"
     scopeNote := "只表达本条路径；否定不排除其他法律依据。"
     externalFacts := ["所有事实、因果关系及责任作用由外部认定。"] },
   fun f => f.thirdPartyCausedDamage⟩

@[legal_model] def omissionResponsibility : LegalModel (ThirdPartyFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "admin-compensation-spc-2022" "最高人民法院关于审理行政赔偿案件若干问题的规定", "2021-12-06", .ordinary 24, "1"⟩
                 quotation := "由于第三人行为造成公民、法人或者其他组织损害的，应当由第三人依法承担侵权赔偿责任；第三人赔偿不足、无力承担赔偿责任或者下落不明，行政机关又未尽保护、监管、救助等法定义务的，人民法院应当根据行政机关未尽法定义务在损害发生和结果中的作用大小，确定其承担相应的行政赔偿责任。" }
     methods := [.literal]
     conclusion := "按不作为作用确定相应责任，不预设履行先后。"
     scopeNote := "只表达本条路径；否定不排除其他法律依据。"
     externalFacts := ["所有事实、因果关系及责任作用由外部认定。"] },
   fun f => f.thirdPartyCausedDamage.and ((f.insufficient.or (f.unable.or f.missing)).and f.failureOfDuty)⟩

@[legal_model] def marketPrice : LegalModel (ValuationFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "admin-compensation-spc-2022" "最高人民法院关于审理行政赔偿案件若干问题的规定", "2021-12-06", .ordinary 27, "1"⟩
                 quotation := "违法行政行为造成公民、法人或者其他组织财产损害，不能返还财产或者恢复原状的，按照损害发生时该财产的市场价格计算损失。市场价格无法确定，或者该价格不足以弥补公民、法人或者其他组织损失的，可以采用其他合理方式计算。" }
     methods := [.literal]
     conclusion := "以损害发生时市场价格计算损失。"
     scopeNote := "只表达本条路径；否定不排除其他法律依据。"
     externalFacts := ["所有事实、因果关系及责任作用由外部认定。"] },
   fun f => f.unlawfulActCausedPropertyDamage.and f.cannotReturnOrRestore⟩

@[legal_model] def alternativeValuation : LegalModel (ValuationFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "admin-compensation-spc-2022" "最高人民法院关于审理行政赔偿案件若干问题的规定", "2021-12-06", .ordinary 27, "1"⟩
                 quotation := "违法行政行为造成公民、法人或者其他组织财产损害，不能返还财产或者恢复原状的，按照损害发生时该财产的市场价格计算损失。市场价格无法确定，或者该价格不足以弥补公民、法人或者其他组织损失的，可以采用其他合理方式计算。" }
     methods := [.literal]
     conclusion := "可以采用其他合理方式；不预设具体方法。"
     scopeNote := "只表达本条路径；否定不排除其他法律依据。"
     externalFacts := ["所有事实、因果关系及责任作用由外部认定。"] },
   fun f => f.unlawfulActCausedPropertyDamage.and (f.cannotReturnOrRestore.and (f.priceUnascertainable.or f.priceInsufficient))⟩

@[legal_model] def compensationFloor : LegalModel (FloorFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "admin-compensation-spc-2022" "最高人民法院关于审理行政赔偿案件若干问题的规定", "2021-12-06", .ordinary 27, "2"⟩
                 quotation := "违法征收征用土地、房屋，人民法院判决给予被征收人的行政赔偿，不得少于被征收人依法应当获得的安置补偿权益。" }
     methods := [.literal]
     conclusion := "判决赔偿不得少于依法应得安置补偿权益。"
     scopeNote := "只表达本条路径；否定不排除其他法律依据。"
     externalFacts := ["所有事实、因果关系及责任作用由外部认定。"] },
   fun f => f.unlawfulLandOrHouseTaking.and f.courtAwardsCompensation⟩

theorem evidenceDuty_established (f : EvidenceFacts) :
    evidenceDuty.expected f = .established ↔ f.claimInjuryDuringRestriction = .established ∧ (f.deniesDamage = .established ∨ f.deniesCausation = .established) := by
  simp only [evidenceDuty, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem falseMaterialResponsibility_established (f : FalseMaterialFacts) :
    falseMaterialResponsibility.expected f = .established ↔ f.falseMaterialCausedUnlawfulAct = .established ∧ f.actCausedDamage = .established ∧ f.dueCare = .negated := by
  simp only [falseMaterialResponsibility, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem dueCareExclusion_established (f : FalseMaterialFacts) :
    dueCareExclusion.expected f = .established ↔ f.falseMaterialCausedUnlawfulAct = .established ∧ f.actCausedDamage = .established ∧ f.dueCare = .established := by
  simp only [dueCareExclusion, FactStatus.and_eq_established_iff]

theorem thirdPartyLiability_established (f : ThirdPartyFacts) :
    thirdPartyLiability.expected f = .established ↔ f.thirdPartyCausedDamage = .established := by
  simp only [thirdPartyLiability]

theorem omissionResponsibility_established (f : ThirdPartyFacts) :
    omissionResponsibility.expected f = .established ↔ f.thirdPartyCausedDamage = .established ∧ (f.insufficient = .established ∨ f.unable = .established ∨ f.missing = .established) ∧ f.failureOfDuty = .established := by
  simp only [omissionResponsibility, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem marketPrice_established (f : ValuationFacts) :
    marketPrice.expected f = .established ↔ f.unlawfulActCausedPropertyDamage = .established ∧ f.cannotReturnOrRestore = .established := by
  simp only [marketPrice, FactStatus.and_eq_established_iff]

theorem alternativeValuation_established (f : ValuationFacts) :
    alternativeValuation.expected f = .established ↔ f.unlawfulActCausedPropertyDamage = .established ∧ f.cannotReturnOrRestore = .established ∧ (f.priceUnascertainable = .established ∨ f.priceInsufficient = .established) := by
  simp only [alternativeValuation, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem compensationFloor_established (f : FloorFacts) :
    compensationFloor.expected f = .established ↔ f.unlawfulLandOrHouseTaking = .established ∧ f.courtAwardsCompensation = .established := by
  simp only [compensationFloor, FactStatus.and_eq_established_iff]

example : evidenceDuty.expected ⟨.established, .negated, .established⟩ = .established := by decide
example : falseMaterialResponsibility.expected ⟨.established, .established, .undetermined⟩ = .undetermined := by decide
example : omissionResponsibility.expected ⟨.established, .negated, .established, .undetermined, .established⟩ = .established := by decide
example : omissionResponsibility.expected ⟨.established, .established, .negated, .negated, .established⟩ = .established := by decide
example : omissionResponsibility.expected ⟨.established, .negated, .negated, .established, .established⟩ = .established := by decide
example : omissionResponsibility.expected ⟨.established, .negated, .negated, .negated, .established⟩ = .negated := by decide
example : dueCareExclusion.expected ⟨.established, .established, .established⟩ = .established := by decide
example : alternativeValuation.expected ⟨.established, .established, .negated, .undetermined⟩ = .undetermined := by decide

theorem evidenceDuty_negated (f : EvidenceFacts) :
    evidenceDuty.expected f = .negated ↔ f.claimInjuryDuringRestriction = .negated ∨ (f.deniesDamage = .negated ∧ f.deniesCausation = .negated) := by
  cases f with
  | mk claimInjuryDuringRestriction deniesDamage deniesCausation =>
    cases claimInjuryDuringRestriction <;> cases deniesDamage <;> cases deniesCausation <;> decide

theorem evidenceDuty_undetermined (f : EvidenceFacts) :
    evidenceDuty.expected f = .undetermined ↔
      evidenceDuty.expected f ≠ .established ∧ evidenceDuty.expected f ≠ .negated := by
  cases h : evidenceDuty.expected f <;> simp

theorem falseMaterialResponsibility_negated (f : FalseMaterialFacts) :
    falseMaterialResponsibility.expected f = .negated ↔ f.falseMaterialCausedUnlawfulAct = .negated ∨ f.actCausedDamage = .negated ∨ f.dueCare = .established := by
  cases f with
  | mk falseMaterialCausedUnlawfulAct actCausedDamage dueCare =>
    cases falseMaterialCausedUnlawfulAct <;> cases actCausedDamage <;> cases dueCare <;> decide

theorem falseMaterialResponsibility_undetermined (f : FalseMaterialFacts) :
    falseMaterialResponsibility.expected f = .undetermined ↔
      falseMaterialResponsibility.expected f ≠ .established ∧ falseMaterialResponsibility.expected f ≠ .negated := by
  cases h : falseMaterialResponsibility.expected f <;> simp

theorem dueCareExclusion_negated (f : FalseMaterialFacts) :
    dueCareExclusion.expected f = .negated ↔ f.falseMaterialCausedUnlawfulAct = .negated ∨ f.actCausedDamage = .negated ∨ f.dueCare = .negated := by
  cases f with
  | mk falseMaterialCausedUnlawfulAct actCausedDamage dueCare =>
    cases falseMaterialCausedUnlawfulAct <;> cases actCausedDamage <;> cases dueCare <;> decide

theorem dueCareExclusion_undetermined (f : FalseMaterialFacts) :
    dueCareExclusion.expected f = .undetermined ↔
      dueCareExclusion.expected f ≠ .established ∧ dueCareExclusion.expected f ≠ .negated := by
  cases h : dueCareExclusion.expected f <;> simp

theorem thirdPartyLiability_negated (f : ThirdPartyFacts) :
    thirdPartyLiability.expected f = .negated ↔ f.thirdPartyCausedDamage = .negated := by
  cases f with
  | mk thirdPartyCausedDamage insufficient unable missing failureOfDuty =>
    cases thirdPartyCausedDamage <;> cases insufficient <;> cases unable <;> cases missing <;> cases failureOfDuty <;> decide

theorem thirdPartyLiability_undetermined (f : ThirdPartyFacts) :
    thirdPartyLiability.expected f = .undetermined ↔
      thirdPartyLiability.expected f ≠ .established ∧ thirdPartyLiability.expected f ≠ .negated := by
  cases h : thirdPartyLiability.expected f <;> simp

theorem omissionResponsibility_negated (f : ThirdPartyFacts) :
    omissionResponsibility.expected f = .negated ↔ f.thirdPartyCausedDamage = .negated ∨ (f.insufficient = .negated ∧ f.unable = .negated ∧ f.missing = .negated) ∨ f.failureOfDuty = .negated := by
  cases f with
  | mk thirdPartyCausedDamage insufficient unable missing failureOfDuty =>
    cases thirdPartyCausedDamage <;> cases insufficient <;> cases unable <;> cases missing <;> cases failureOfDuty <;> decide

theorem omissionResponsibility_undetermined (f : ThirdPartyFacts) :
    omissionResponsibility.expected f = .undetermined ↔
      omissionResponsibility.expected f ≠ .established ∧ omissionResponsibility.expected f ≠ .negated := by
  cases h : omissionResponsibility.expected f <;> simp

theorem marketPrice_negated (f : ValuationFacts) :
    marketPrice.expected f = .negated ↔ f.unlawfulActCausedPropertyDamage = .negated ∨ f.cannotReturnOrRestore = .negated := by
  cases f with
  | mk unlawfulActCausedPropertyDamage cannotReturnOrRestore priceUnascertainable priceInsufficient =>
    cases unlawfulActCausedPropertyDamage <;> cases cannotReturnOrRestore <;> cases priceUnascertainable <;> cases priceInsufficient <;> decide

theorem marketPrice_undetermined (f : ValuationFacts) :
    marketPrice.expected f = .undetermined ↔
      marketPrice.expected f ≠ .established ∧ marketPrice.expected f ≠ .negated := by
  cases h : marketPrice.expected f <;> simp

theorem alternativeValuation_negated (f : ValuationFacts) :
    alternativeValuation.expected f = .negated ↔ f.unlawfulActCausedPropertyDamage = .negated ∨ f.cannotReturnOrRestore = .negated ∨ (f.priceUnascertainable = .negated ∧ f.priceInsufficient = .negated) := by
  cases f with
  | mk unlawfulActCausedPropertyDamage cannotReturnOrRestore priceUnascertainable priceInsufficient =>
    cases unlawfulActCausedPropertyDamage <;> cases cannotReturnOrRestore <;> cases priceUnascertainable <;> cases priceInsufficient <;> decide

theorem alternativeValuation_undetermined (f : ValuationFacts) :
    alternativeValuation.expected f = .undetermined ↔
      alternativeValuation.expected f ≠ .established ∧ alternativeValuation.expected f ≠ .negated := by
  cases h : alternativeValuation.expected f <;> simp

theorem compensationFloor_negated (f : FloorFacts) :
    compensationFloor.expected f = .negated ↔ f.unlawfulLandOrHouseTaking = .negated ∨ f.courtAwardsCompensation = .negated := by
  cases f with
  | mk unlawfulLandOrHouseTaking courtAwardsCompensation =>
    cases unlawfulLandOrHouseTaking <;> cases courtAwardsCompensation <;> decide

theorem compensationFloor_undetermined (f : FloorFacts) :
    compensationFloor.expected f = .undetermined ↔
      compensationFloor.expected f ≠ .established ∧ compensationFloor.expected f ≠ .negated := by
  cases h : compensationFloor.expected f <;> simp

theorem evidenceDuty_source :
    evidenceDuty.reading.source.provision.law = .pending "admin-compensation-spc-2022" "最高人民法院关于审理行政赔偿案件若干问题的规定" ∧
    evidenceDuty.reading.source.provision.edition = "2021-12-06" ∧
    evidenceDuty.reading.source.provision.article = .ordinary 12 ∧
    evidenceDuty.reading.source.provision.paragraph = "1" ∧
    evidenceDuty.reading.source.quotation = "原告主张其被限制人身自由期间受到身体伤害，被告否认相关损害事实或者损害与违法行政行为存在因果关系的，被告应当提供相应的证据证明。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem falseMaterialResponsibility_source :
    falseMaterialResponsibility.reading.source.provision.law = .pending "admin-compensation-spc-2022" "最高人民法院关于审理行政赔偿案件若干问题的规定" ∧
    falseMaterialResponsibility.reading.source.provision.edition = "2021-12-06" ∧
    falseMaterialResponsibility.reading.source.provision.article = .ordinary 23 ∧
    falseMaterialResponsibility.reading.source.provision.paragraph = "1" ∧
    falseMaterialResponsibility.reading.source.quotation = "由于第三人提供虚假材料，导致行政机关作出的行政行为违法，造成公民、法人或者其他组织损害的，人民法院应当根据违法行政行为在损害发生和结果中的作用大小，确定行政机关承担相应的行政赔偿责任；行政机关已经尽到审慎审查义务的，不承担行政赔偿责任。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem dueCareExclusion_source :
    dueCareExclusion.reading.source.provision.law = .pending "admin-compensation-spc-2022" "最高人民法院关于审理行政赔偿案件若干问题的规定" ∧
    dueCareExclusion.reading.source.provision.edition = "2021-12-06" ∧
    dueCareExclusion.reading.source.provision.article = .ordinary 23 ∧
    dueCareExclusion.reading.source.provision.paragraph = "1" ∧
    dueCareExclusion.reading.source.quotation = "由于第三人提供虚假材料，导致行政机关作出的行政行为违法，造成公民、法人或者其他组织损害的，人民法院应当根据违法行政行为在损害发生和结果中的作用大小，确定行政机关承担相应的行政赔偿责任；行政机关已经尽到审慎审查义务的，不承担行政赔偿责任。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem thirdPartyLiability_source :
    thirdPartyLiability.reading.source.provision.law = .pending "admin-compensation-spc-2022" "最高人民法院关于审理行政赔偿案件若干问题的规定" ∧
    thirdPartyLiability.reading.source.provision.edition = "2021-12-06" ∧
    thirdPartyLiability.reading.source.provision.article = .ordinary 24 ∧
    thirdPartyLiability.reading.source.provision.paragraph = "1" ∧
    thirdPartyLiability.reading.source.quotation = "由于第三人行为造成公民、法人或者其他组织损害的，应当由第三人依法承担侵权赔偿责任；第三人赔偿不足、无力承担赔偿责任或者下落不明，行政机关又未尽保护、监管、救助等法定义务的，人民法院应当根据行政机关未尽法定义务在损害发生和结果中的作用大小，确定其承担相应的行政赔偿责任。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem omissionResponsibility_source :
    omissionResponsibility.reading.source.provision.law = .pending "admin-compensation-spc-2022" "最高人民法院关于审理行政赔偿案件若干问题的规定" ∧
    omissionResponsibility.reading.source.provision.edition = "2021-12-06" ∧
    omissionResponsibility.reading.source.provision.article = .ordinary 24 ∧
    omissionResponsibility.reading.source.provision.paragraph = "1" ∧
    omissionResponsibility.reading.source.quotation = "由于第三人行为造成公民、法人或者其他组织损害的，应当由第三人依法承担侵权赔偿责任；第三人赔偿不足、无力承担赔偿责任或者下落不明，行政机关又未尽保护、监管、救助等法定义务的，人民法院应当根据行政机关未尽法定义务在损害发生和结果中的作用大小，确定其承担相应的行政赔偿责任。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem marketPrice_source :
    marketPrice.reading.source.provision.law = .pending "admin-compensation-spc-2022" "最高人民法院关于审理行政赔偿案件若干问题的规定" ∧
    marketPrice.reading.source.provision.edition = "2021-12-06" ∧
    marketPrice.reading.source.provision.article = .ordinary 27 ∧
    marketPrice.reading.source.provision.paragraph = "1" ∧
    marketPrice.reading.source.quotation = "违法行政行为造成公民、法人或者其他组织财产损害，不能返还财产或者恢复原状的，按照损害发生时该财产的市场价格计算损失。市场价格无法确定，或者该价格不足以弥补公民、法人或者其他组织损失的，可以采用其他合理方式计算。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem alternativeValuation_source :
    alternativeValuation.reading.source.provision.law = .pending "admin-compensation-spc-2022" "最高人民法院关于审理行政赔偿案件若干问题的规定" ∧
    alternativeValuation.reading.source.provision.edition = "2021-12-06" ∧
    alternativeValuation.reading.source.provision.article = .ordinary 27 ∧
    alternativeValuation.reading.source.provision.paragraph = "1" ∧
    alternativeValuation.reading.source.quotation = "违法行政行为造成公民、法人或者其他组织财产损害，不能返还财产或者恢复原状的，按照损害发生时该财产的市场价格计算损失。市场价格无法确定，或者该价格不足以弥补公民、法人或者其他组织损失的，可以采用其他合理方式计算。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem compensationFloor_source :
    compensationFloor.reading.source.provision.law = .pending "admin-compensation-spc-2022" "最高人民法院关于审理行政赔偿案件若干问题的规定" ∧
    compensationFloor.reading.source.provision.edition = "2021-12-06" ∧
    compensationFloor.reading.source.provision.article = .ordinary 27 ∧
    compensationFloor.reading.source.provision.paragraph = "2" ∧
    compensationFloor.reading.source.quotation = "违法征收征用土地、房屋，人民法院判决给予被征收人的行政赔偿，不得少于被征收人依法应当获得的安置补偿权益。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end CnLaw.Semantics.AdministrativeLitigation.AdministrativeCompensation
