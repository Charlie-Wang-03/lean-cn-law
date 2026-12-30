import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

namespace CnLaw.Semantics.Procedural.Maritime.SeafarerDisputes
open CnLaw CnLaw.Organization

@[legal_model] structure ConfirmationFacts where
  privilege : FactStatus
  noArrest : FactStatus
  onlyConfirmation : FactStatus
  sameShip : FactStatus
  withinPeriod : FactStatus
  applicable : FactStatus

@[legal_model] def confirmation : LegalModel (ConfirmationFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "seafarer-disputes-interpretation" "最高人民法院关于审理涉船员纠纷案件若干问题的规定", "2020-06-08", .ordinary 6, "1"⟩
                 quotation := "具有船舶优先权的海事请求，船员未依照《中华人民共和国海商法》第二十八条的规定请求扣押产生船舶优先权的船舶，仅请求确认其在一定期限内对该产生船舶优先权的船舶享有优先权的，应予支持。" }
     supporting := [⟨{ provision := ⟨.pending "seafarer-disputes-interpretation" "最高人民法院关于审理涉船员纠纷案件若干问题的规定", "2020-06-08", .ordinary 6, "2"⟩, quotation := "前款规定的期限自优先权产生之日起以一年为限。" }, .relatedProvision, "期间计算和新法衔接另核。"⟩]
     methods := [.literal], conclusion := "支持特定确认请求。"
     scopeNote := "期限及版本适用外部认定；确认不等同行使。"
     externalFacts := ["权利、请求、船舶、期限、适用版本。"] },
   fun f => f.privilege.and (f.noArrest.and (f.onlyConfirmation.and (f.sameShip.and (f.withinPeriod.and f.applicable))))⟩

@[legal_model] structure PreservationFacts where
  privilege : FactStatus
  noOperationLimit : FactStatus
  onlyDispositionLimit : FactStatus
  claimArrest : FactStatus
  applicable : FactStatus

@[legal_model] def preservation : LegalModel (PreservationFacts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "seafarer-disputes-interpretation" "最高人民法院关于审理涉船员纠纷案件若干问题的规定", "2020-06-08", .ordinary 7, "1"⟩
                 quotation := "具有船舶优先权的海事请求，船员未申请限制船舶继续营运，仅申请对船舶采取限制处分、限制抵押等保全措施的，应予支持。船员主张该保全措施构成《中华人民共和国海商法》第二十八条规定的船舶扣押的，不予支持。" }
     methods := [.literal], conclusion := "支持保全；不支持该措施构成扣押的主张。"
     scopeNote := "第二项不判定是否另有扣押。"
     externalFacts := ["权利、申请范围、扣押主张、适用版本。"] },
   fun f => let scope := f.privilege.and (f.noOperationLimit.and (f.onlyDispositionLimit.and f.applicable))
     (scope, scope.and f.claimArrest)⟩

@[legal_model] structure FeeFacts where
  connectedWork : FactStatus
  supportedCategory : FactStatus
  excludedCategory : FactStatus
  claimed : FactStatus
  applicable : FactStatus

@[legal_model] def fees : LegalModel (FeeFacts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "seafarer-disputes-interpretation" "最高人民法院关于审理涉船员纠纷案件若干问题的规定", "2020-06-08", .ordinary 8, "1"⟩
                 quotation := "因登船、在船工作、离船遣返产生的下列工资、其他劳动报酬，船员主张船舶优先权的，应予支持：（一）正常工作时间的报酬或基本工资；（二）延长工作时间的加班工资，休息日、法定休假日加班工资；（三）在船服务期间的奖金、相关津贴和补贴，以及特殊情况下支付的工资等；（四）未按期支付上述款项产生的孳息。" }
     supporting := [⟨{ provision := ⟨.pending "seafarer-disputes-interpretation" "最高人民法院关于审理涉船员纠纷案件若干问题的规定", "2020-06-08", .ordinary 8, "2"⟩, quotation := "《中华人民共和国劳动法》和《中华人民共和国劳动合同法》中规定的相关经济补偿金、赔偿金，未依据《中华人民共和国劳动合同法》第八十二条之规定签订书面劳动合同而应支付的双倍工资，以及因未按期支付本款规定的前述费用而产生的孳息，船员主张船舶优先权的，不予支持。" }, .relatedProvision, "第二款费用优先权主张不予支持。"⟩]
     methods := [.literal], conclusion := "分别判断支持和不支持的请求。"
     scopeNote := "分类及孳息本金外部认定；不决定普通债权。"
     externalFacts := ["费用种类、因果关系、主张、版本适用。"] },
   fun f => (f.connectedWork.and (f.supportedCategory.and (f.claimed.and f.applicable)),
     f.excludedCategory.and (f.claimed.and f.applicable))⟩

@[legal_model] structure AssignmentFacts where
  qualifyingExpense : FactStatus
  ownerUnpaid : FactStatus
  advanced : FactStatus
  assignedCorresponding : FactStatus
  claimTransferredPortion : FactStatus
  confirmationOrExercise : FactStatus
  applicable : FactStatus

@[legal_model] def assignment : LegalModel (AssignmentFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "seafarer-disputes-interpretation" "最高人民法院关于审理涉船员纠纷案件若干问题的规定", "2020-06-08", .ordinary 9, "1"⟩
                 quotation := "船员因登船、在船工作、离船遣返而产生的工资、其他劳动报酬、船员遣返费用、社会保险费用，船舶所有人未依约支付，第三方向船员垫付全部或部分费用，船员将相应的海事请求权转让给第三方，第三方就受让的海事请求权请求确认或行使船舶优先权的，应予支持。" }
     methods := [.literal], conclusion := "支持受让部分确认或行使请求。"
     scopeNote := "部分垫付足够；垫付不自动证明转让。"
     externalFacts := ["费用、未依约支付、垫付、转让、请求范围、版本适用。"] },
   fun f => f.qualifyingExpense.and (f.ownerUnpaid.and (f.advanced.and (f.assignedCorresponding.and (f.claimTransferredPortion.and (f.confirmationOrExercise.and f.applicable)))))⟩

/-- 固定公告版的法源身份、通过日期及条款位置；不预断版本适用。 -/
theorem seafarer_source_positions :
    confirmation.provision = ⟨.pending "seafarer-disputes-interpretation" "最高人民法院关于审理涉船员纠纷案件若干问题的规定", "2020-06-08", .ordinary 6, "1"⟩ ∧
    confirmation.supporting.map (·.provision) = [⟨.pending "seafarer-disputes-interpretation" "最高人民法院关于审理涉船员纠纷案件若干问题的规定", "2020-06-08", .ordinary 6, "2"⟩] ∧
    preservation.provision = ⟨.pending "seafarer-disputes-interpretation" "最高人民法院关于审理涉船员纠纷案件若干问题的规定", "2020-06-08", .ordinary 7, "1"⟩ ∧
    fees.provision = ⟨.pending "seafarer-disputes-interpretation" "最高人民法院关于审理涉船员纠纷案件若干问题的规定", "2020-06-08", .ordinary 8, "1"⟩ ∧
    fees.supporting.map (·.provision) = [⟨.pending "seafarer-disputes-interpretation" "最高人民法院关于审理涉船员纠纷案件若干问题的规定", "2020-06-08", .ordinary 8, "2"⟩] ∧
    assignment.provision = ⟨.pending "seafarer-disputes-interpretation" "最高人民法院关于审理涉船员纠纷案件若干问题的规定", "2020-06-08", .ordinary 9, "1"⟩ := by decide

theorem confirmation_spec (f : ConfirmationFacts) : confirmation.expected f =
    f.privilege.and (f.noArrest.and (f.onlyConfirmation.and (f.sameShip.and (f.withinPeriod.and f.applicable)))) := rfl

theorem preservation_spec (f : PreservationFacts) : preservation.expected f =
    (f.privilege.and (f.noOperationLimit.and (f.onlyDispositionLimit.and f.applicable)),
     (f.privilege.and (f.noOperationLimit.and (f.onlyDispositionLimit.and f.applicable))).and f.claimArrest) := rfl

theorem fees_spec (f : FeeFacts) : fees.expected f =
    (f.connectedWork.and (f.supportedCategory.and (f.claimed.and f.applicable)),
     f.excludedCategory.and (f.claimed.and f.applicable)) := rfl

theorem assignment_spec (f : AssignmentFacts) : assignment.expected f =
    f.qualifyingExpense.and (f.ownerUnpaid.and (f.advanced.and (f.assignedCorresponding.and (f.claimTransferredPortion.and (f.confirmationOrExercise.and f.applicable))))) := rfl

/-- 在其余条件成立时，待核事实沿实际输出保留；不要求输入属于预先筛选的子域。 -/
theorem confirmation_same_ship_status (s : FactStatus) :
    confirmation.expected ⟨.established, .established, .established, s, .established, .established⟩ = s := by
  cases s <;> rfl

theorem preservation_claim_status (s : FactStatus) :
    preservation.expected ⟨.established, .established, .established, s, .established⟩ = (.established, s) := by
  cases s <;> rfl

theorem fees_category_status (s : FactStatus) :
    fees.expected ⟨.established, s, .negated, .established, .established⟩ = (s, .negated) := by
  cases s <;> rfl

theorem assignment_transfer_status (s : FactStatus) :
    assignment.expected ⟨.established, .established, .established, s, .established, .established, .established⟩ = s := by
  cases s <;> rfl

example : preservation.expected ⟨.established, .established, .established, .established, .established⟩ = (.established, .established) := by decide
example : fees.expected ⟨.established, .established, .negated, .established, .established⟩ = (.established, .negated) := by decide
example : fees.expected ⟨.undetermined, .negated, .established, .established, .established⟩ = (.negated, .established) := by decide
example : assignment.expected ⟨.established, .established, .established, .undetermined, .established, .established, .established⟩ = .undetermined := by decide
example : assignment.expected ⟨.established, .established, .established, .negated, .established, .established, .established⟩ = .negated := by decide

end CnLaw.Semantics.Procedural.Maritime.SeafarerDisputes
