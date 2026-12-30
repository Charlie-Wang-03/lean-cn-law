import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2025〕8号，2024-12-24通过，2025-06-01施行。仅表示列举分支，竞合不预判。 -/
namespace CnLaw.Semantics.Procedural.GovernmentInformationDisclosure.AccessAndLitigation
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  claimsPublished : FactStatus
  published : FactStatus
  repeatApplication : FactStatus
  noRepeatReply : FactStatus
  filed : FactStatus
  publishedDuringSuit : FactStatus
  continuedClaimIllegality : FactStatus
  originalRefusalOrLateReply : FactStatus
  contentPublic : FactStatus
  notifiedMethod : FactStatus
  notifiedChannel : FactStatus
  notifiedTime : FactStatus
  actuallyObtained : FactStatus

@[legal_model] def burden : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "government-information-disclosure-judicial-interpretation-2025" "最高人民法院关于审理政府信息公开行政案件适用法律若干问题的解释", "2024-12-24", .ordinary 5, "2.1"⟩
                 quotation := "被告主张政府信息已经公开的，应当就公开的事实举证，并向人民法院提交其已告知申请人获取该政府信息方式、途径等证据；" }
     methods := [.literal]
     conclusion := "被告主张已公开时，两项举证义务产生；是否履行以及事实是否成立另核。"
     scopeNote := "仅该项的局部条件；其他事由、实际获取和竞合处理不由此确定。"
     externalFacts := ["各事实需独立查明；未查明不等于不存在。"] },
   fun f => f.claimsPublished⟩

@[legal_model] def repeatRule : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "government-information-disclosure-judicial-interpretation-2025" "最高人民法院关于审理政府信息公开行政案件适用法律若干问题的解释", "2024-12-24", .ordinary 10, "2.4"⟩
                 quotation := "申请人重复申请公开已经予以公开的政府信息，行政机关作出不予重复处理答复的；" }
     supporting := [{ source := { provision := ⟨.pending "government-information-disclosure-judicial-interpretation-2025" "最高人民法院关于审理政府信息公开行政案件适用法律若干问题的解释", "2024-12-24", .ordinary 10, "2"⟩, quotation := "有下列情形之一的，人民法院裁定不予立案；已经立案的，裁定驳回起诉：" }, role := .relatedProvision, scopeNote := "本条列举项的裁判主句。" }]
     methods := [.literal]
     conclusion := "符合该项时依立案状态区分不予立案和驳回起诉。"
     scopeNote := "仅该项的局部条件；其他事由、实际获取和竞合处理不由此确定。"
     externalFacts := ["各事实需独立查明；未查明不等于不存在。"] },
   fun f => f.repeatApplication.and (f.published.and f.noRepeatReply)⟩

@[legal_model] def duringSuit : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "government-information-disclosure-judicial-interpretation-2025" "最高人民法院关于审理政府信息公开行政案件适用法律若干问题的解释", "2024-12-24", .ordinary 12, "1.2"⟩
                 quotation := "被告在诉讼程序中公开政府信息，原告仍然要求确认原不予公开或者逾期不予答复行为违法的；" }
     supporting := [{ source := { provision := ⟨.pending "government-information-disclosure-judicial-interpretation-2025" "最高人民法院关于审理政府信息公开行政案件适用法律若干问题的解释", "2024-12-24", .ordinary 12, "1"⟩, quotation := "有下列情形之一的，人民法院判决确认违法：" }, role := .relatedProvision, scopeNote := "本条列举项的裁判主句。" }]
     methods := [.literal]
     conclusion := "本项条件成立时确认原行为违法；不推定放弃请求。"
     scopeNote := "仅该项的局部条件；其他事由、实际获取和竞合处理不由此确定。"
     externalFacts := ["各事实需独立查明；未查明不等于不存在。"] },
   fun f => f.publishedDuringSuit.and (f.continuedClaimIllegality.and f.originalRefusalOrLateReply)⟩

@[legal_model] def publicContent : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "government-information-disclosure-judicial-interpretation-2025" "最高人民法院关于审理政府信息公开行政案件适用法律若干问题的解释", "2024-12-24", .ordinary 14, "1.2"⟩
                 quotation := "申请公开的政府信息内容已经向公众公开，被告告知申请人获取该政府信息的方式、途径和时间的；" }
     supporting := [{ source := { provision := ⟨.pending "government-information-disclosure-judicial-interpretation-2025" "最高人民法院关于审理政府信息公开行政案件适用法律若干问题的解释", "2024-12-24", .ordinary 14, "1"⟩, quotation := "有下列情形之一的，人民法院判决驳回原告的诉讼请求：" }, role := .relatedProvision, scopeNote := "本条列举项的裁判主句。" }]
     methods := [.literal]
     conclusion := "本项条件成立时判决驳回诉讼请求；不推定已实际取得。"
     scopeNote := "仅该项的局部条件；其他事由、实际获取和竞合处理不由此确定。"
     externalFacts := ["各事实需独立查明；未查明不等于不存在。"] },
   fun f => f.contentPublic.and (f.notifiedMethod.and (f.notifiedChannel.and f.notifiedTime))⟩

@[legal_model] def combined : LegalModel (Facts → FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := burden.reading.source
     supporting := [{ source := repeatRule.reading.source, role := .relatedProvision, scopeNote := "重复申请程序分流。" },
       { source := duringSuit.reading.source, role := .relatedProvision, scopeNote := "诉讼中公开及确认违法。" },
       { source := publicContent.reading.source, role := .relatedProvision, scopeNote := "已公开内容的诉讼请求。" }] ++ repeatRule.reading.supporting ++ duringSuit.reading.supporting ++ publicContent.reading.supporting
     methods := [.literal]
     conclusion := "顺序为举证责任、未立案不予立案、已立案驳回起诉、确认违法、驳回诉讼请求。"
     scopeNote := "并列保留各项可能适用，不确定竞合优先级；实际获取不自动决定任何分支。"
     externalFacts := ["各事实分别查明，尤其区分公开、告知和取得。"] },
   fun f => (burden.expected f, (repeatRule.expected f).and f.filed.not,
     (repeatRule.expected f).and f.filed, duringSuit.expected f, publicContent.expected f)⟩

theorem combined_complete (f : Facts) :
    combined.expected f =
      (f.claimsPublished,
       (f.repeatApplication.and (f.published.and f.noRepeatReply)).and f.filed.not,
       (f.repeatApplication.and (f.published.and f.noRepeatReply)).and f.filed,
       f.publishedDuringSuit.and (f.continuedClaimIllegality.and f.originalRefusalOrLateReply),
       f.contentPublic.and (f.notifiedMethod.and (f.notifiedChannel.and f.notifiedTime))) := by rfl

theorem burden_independent_of_actual_acquisition (f : Facts) :
    burden.expected {f with actuallyObtained := .undetermined} =
    burden.expected {f with actuallyObtained := .negated} := by rfl

theorem public_unknown_time :
    publicContent.expected ⟨.established, .established, .established, .established,
      .established, .established, .established, .established, .established,
      .established, .established, .undetermined, .undetermined⟩ = .undetermined := by decide

theorem repeat_without_reply :
    repeatRule.expected ⟨.established, .established, .established, .negated,
      .established, .established, .established, .established, .established,
      .established, .established, .established, .undetermined⟩ = .negated := by decide

theorem suit_publication_does_not_erase_claim :
    duringSuit.expected ⟨.established, .established, .established, .established,
      .established, .established, .established, .established, .established,
      .established, .established, .established, .established⟩ = .established := by decide

theorem burden_source_exact :
    burden.reading.source.provision.law = .pending "government-information-disclosure-judicial-interpretation-2025" "最高人民法院关于审理政府信息公开行政案件适用法律若干问题的解释" ∧
    burden.reading.source.provision.edition = "2024-12-24" ∧
    burden.reading.source.provision.article = .ordinary 5 ∧
    burden.reading.source.provision.paragraph = "2.1" ∧
    burden.reading.source.quotation = "被告主张政府信息已经公开的，应当就公开的事实举证，并向人民法院提交其已告知申请人获取该政府信息方式、途径等证据；" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem repeat_source_exact :
    repeatRule.reading.source.provision.law = .pending "government-information-disclosure-judicial-interpretation-2025" "最高人民法院关于审理政府信息公开行政案件适用法律若干问题的解释" ∧
    repeatRule.reading.source.provision.edition = "2024-12-24" ∧
    repeatRule.reading.source.provision.article = .ordinary 10 ∧
    repeatRule.reading.source.provision.paragraph = "2.4" ∧
    repeatRule.reading.source.quotation = "申请人重复申请公开已经予以公开的政府信息，行政机关作出不予重复处理答复的；" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem duringSuit_source_exact :
    duringSuit.reading.source.provision.law = .pending "government-information-disclosure-judicial-interpretation-2025" "最高人民法院关于审理政府信息公开行政案件适用法律若干问题的解释" ∧
    duringSuit.reading.source.provision.edition = "2024-12-24" ∧
    duringSuit.reading.source.provision.article = .ordinary 12 ∧
    duringSuit.reading.source.provision.paragraph = "1.2" ∧
    duringSuit.reading.source.quotation = "被告在诉讼程序中公开政府信息，原告仍然要求确认原不予公开或者逾期不予答复行为违法的；" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem publicContent_source_exact :
    publicContent.reading.source.provision.law = .pending "government-information-disclosure-judicial-interpretation-2025" "最高人民法院关于审理政府信息公开行政案件适用法律若干问题的解释" ∧
    publicContent.reading.source.provision.edition = "2024-12-24" ∧
    publicContent.reading.source.provision.article = .ordinary 14 ∧
    publicContent.reading.source.provision.paragraph = "1.2" ∧
    publicContent.reading.source.quotation = "申请公开的政府信息内容已经向公众公开，被告告知申请人获取该政府信息的方式、途径和时间的；" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem supporting_heads_exact :
    repeatRule.reading.supporting = [{ source := { provision := ⟨.pending "government-information-disclosure-judicial-interpretation-2025" "最高人民法院关于审理政府信息公开行政案件适用法律若干问题的解释", "2024-12-24", .ordinary 10, "2"⟩, quotation := "有下列情形之一的，人民法院裁定不予立案；已经立案的，裁定驳回起诉：" }, role := .relatedProvision, scopeNote := "本条列举项的裁判主句。" }] ∧
    duringSuit.reading.supporting = [{ source := { provision := ⟨.pending "government-information-disclosure-judicial-interpretation-2025" "最高人民法院关于审理政府信息公开行政案件适用法律若干问题的解释", "2024-12-24", .ordinary 12, "1"⟩, quotation := "有下列情形之一的，人民法院判决确认违法：" }, role := .relatedProvision, scopeNote := "本条列举项的裁判主句。" }] ∧
    publicContent.reading.supporting = [{ source := { provision := ⟨.pending "government-information-disclosure-judicial-interpretation-2025" "最高人民法院关于审理政府信息公开行政案件适用法律若干问题的解释", "2024-12-24", .ordinary 14, "1"⟩, quotation := "有下列情形之一的，人民法院判决驳回原告的诉讼请求：" }, role := .relatedProvision, scopeNote := "本条列举项的裁判主句。" }] := by exact ⟨rfl, rfl, rfl⟩

end CnLaw.Semantics.Procedural.GovernmentInformationDisclosure.AccessAndLitigation
