import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

namespace CnLaw.Semantics.Family.ProtectionOrderDivorce
open CnLaw CnLaw.Organization

@[legal_model] structure EvidenceFacts where
  caseCovered : FactStatus
  onlyOrder : FactStatus
  specialStandard : FactStatus
  highProbability : FactStatus
  rebuttalUnclear : FactStatus

@[legal_model] def evidenceRule : LegalModel (EvidenceFacts → FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "protection-order-interpretation-2022" "最高人民法院关于办理人身安全保护令案件适用法律若干问题的规定", "2022-07-14", .ordinary 9, "1"⟩
                 quotation := "离婚等案件中，当事人仅以人民法院曾作出人身安全保护令为由，主张存在家庭暴力事实的，人民法院应当根据《最高人民法院关于适用〈中华人民共和国民事诉讼法〉的解释》第一百零八条的规定，综合认定是否存在该事实。" }
     methods := [.literal]
     conclusion := "综合认定、一般标准下两个认定方向和特殊标准分别输出。"
     scopeNote := "法院评价外置；两方向并列，不假设优先次序。"
     supporting := [
       { source := { provision := ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 108, "1"⟩, quotation := "对负有举证证明责任的当事人提供的证据，人民法院经审查并结合相关事实，确信待证事实的存在具有高度可能性的，应当认定该事实存在。" }, role := .relatedProvision, scopeNote := "第108条第1款。" },
       { source := { provision := ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 108, "2"⟩, quotation := "对一方当事人为反驳负有举证证明责任的当事人所主张事实而提供的证据，人民法院经审查并结合相关事实，认为待证事实真伪不明的，应当认定该事实不存在。" }, role := .relatedProvision, scopeNote := "第108条第2款；真伪不明是法院评价，不是信息未定。" },
       { source := { provision := ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 108, "3"⟩, quotation := "法律对于待证事实所应达到的证明标准另有规定的，从其规定。" }, role := .relatedProvision, scopeNote := "第108条第3款。" }]
     externalFacts := ["案件类型、主张依据、特别标准及法院对证据的综合评价。"] },
   fun f => let s := f.caseCovered.and f.onlyOrder
     (s, s.and (f.specialStandard.not.and f.highProbability),
      s.and (f.specialStandard.not.and f.rebuttalUnclear), s.and f.specialStandard)⟩

@[legal_model] structure RefilingFacts where
  divorceCase : FactStatus
  priorDenialOrReconciliation : FactStatus
  laterViolationByRespondent : FactStatus
  violenceByViolation : FactStatus
  courtRecognizes : FactStatus

@[legal_model] def refilingRule : LegalModel (RefilingFacts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "protection-order-interpretation-2022" "最高人民法院关于办理人身安全保护令案件适用法律若干问题的规定", "2022-07-14", .ordinary 11, "1"⟩
                 quotation := "离婚案件中，判决不准离婚或者调解和好后，被申请人违反人身安全保护令实施家庭暴力的，可以认定为民事诉讼法第一百二十七条第七项规定的“新情况、新理由”。" }
     methods := [.literal]
     conclusion := "特定事实可进入认定路径，实际认定由法院判断。"
     scopeNote := "不判断其他新情况、受理、期限或是否准予离婚。"
     supporting := [{ source := { provision := ⟨.registered "cn_09_003", "2023-09-01", .ordinary 127, "1"⟩, quotation := "判决不准离婚和调解和好的离婚案件，判决、调解维持收养关系的案件，没有新情况、新理由，原告在六个月内又起诉的，不予受理。" }, role := .relatedProvision, scopeNote := "2023年修正第127条第7项为后续版本对照，自2024年1月1日施行；解释原转致2021年修正同号条款。不计算完整受理规则。" }]
     externalFacts := ["先前处理、时间先后、违反行为与家暴关系及法院认定。"] },
   fun f => let p := f.divorceCase.and (f.priorDenialOrReconciliation.and
       (f.laterViolationByRespondent.and f.violenceByViolation))
     (p, f.courtRecognizes)⟩

@[legal_model] def combined : LegalModel (EvidenceFacts → RefilingFacts →
    (FactStatus × FactStatus × FactStatus × FactStatus) × (FactStatus × FactStatus)) :=
  ⟨{ source := evidenceRule.reading.source, methods := [.literal]
     conclusion := "并列输出证据评价与再诉路径。"
     scopeNote := "两组输入独立。"
     supporting := [{ source := refilingRule.reading.source, role := .relatedProvision, scopeNote := "第11条。" }]
     externalFacts := ["案件事实及法院评价。"] },
   fun e r => (evidenceRule.expected e, refilingRule.expected r)⟩

theorem evidence_spec (e : EvidenceFacts) : evidenceRule.expected e =
    (e.caseCovered.and e.onlyOrder,
     (e.caseCovered.and e.onlyOrder).and (e.specialStandard.not.and e.highProbability),
     (e.caseCovered.and e.onlyOrder).and (e.specialStandard.not.and e.rebuttalUnclear),
     (e.caseCovered.and e.onlyOrder).and e.specialStandard) := by rfl

theorem refiling_spec (r : RefilingFacts) : refilingRule.expected r =
    (r.divorceCase.and (r.priorDenialOrReconciliation.and (r.laterViolationByRespondent.and r.violenceByViolation)),
     r.courtRecognizes) := by rfl

theorem combined_spec (e : EvidenceFacts) (r : RefilingFacts) :
    combined.expected e r =
      ((e.caseCovered.and e.onlyOrder,
        (e.caseCovered.and e.onlyOrder).and (e.specialStandard.not.and e.highProbability),
        (e.caseCovered.and e.onlyOrder).and (e.specialStandard.not.and e.rebuttalUnclear),
        (e.caseCovered.and e.onlyOrder).and e.specialStandard),
       (r.divorceCase.and (r.priorDenialOrReconciliation.and (r.laterViolationByRespondent.and r.violenceByViolation)),
        r.courtRecognizes)) := by rfl

example : evidenceRule.expected ⟨.established, .established, .negated, .undetermined, .established⟩ =
    (.established, .undetermined, .established, .negated) := by decide
example : refilingRule.expected ⟨.established, .established, .established, .undetermined, .established⟩ =
    (.undetermined, .established) := by decide
example : refilingRule.expected ⟨.established, .established, .negated, .undetermined, .established⟩ =
    (.negated, .established) := by decide
example : refilingRule.expected ⟨.established, .established, .negated, .established, .established⟩ =
    (.negated, .established) := by decide
example : refilingRule.expected ⟨.established, .established, .established, .established, .negated⟩ =
    (.established, .negated) := by decide

theorem source_bindings :
    evidenceRule.reading.source = { provision := ⟨.pending "protection-order-interpretation-2022" "最高人民法院关于办理人身安全保护令案件适用法律若干问题的规定", "2022-07-14", .ordinary 9, "1"⟩, quotation := "离婚等案件中，当事人仅以人民法院曾作出人身安全保护令为由，主张存在家庭暴力事实的，人民法院应当根据《最高人民法院关于适用〈中华人民共和国民事诉讼法〉的解释》第一百零八条的规定，综合认定是否存在该事实。" } ∧
    evidenceRule.reading.supporting.map (fun x => x.source) = [{ provision := ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 108, "1"⟩, quotation := "对负有举证证明责任的当事人提供的证据，人民法院经审查并结合相关事实，确信待证事实的存在具有高度可能性的，应当认定该事实存在。" }, { provision := ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 108, "2"⟩, quotation := "对一方当事人为反驳负有举证证明责任的当事人所主张事实而提供的证据，人民法院经审查并结合相关事实，认为待证事实真伪不明的，应当认定该事实不存在。" }, { provision := ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 108, "3"⟩, quotation := "法律对于待证事实所应达到的证明标准另有规定的，从其规定。" }] ∧
    refilingRule.reading.source = { provision := ⟨.pending "protection-order-interpretation-2022" "最高人民法院关于办理人身安全保护令案件适用法律若干问题的规定", "2022-07-14", .ordinary 11, "1"⟩, quotation := "离婚案件中，判决不准离婚或者调解和好后，被申请人违反人身安全保护令实施家庭暴力的，可以认定为民事诉讼法第一百二十七条第七项规定的“新情况、新理由”。" } ∧
    refilingRule.reading.supporting.map (fun x => x.source) = [{ provision := ⟨.registered "cn_09_003", "2023-09-01", .ordinary 127, "1"⟩, quotation := "判决不准离婚和调解和好的离婚案件，判决、调解维持收养关系的案件，没有新情况、新理由，原告在六个月内又起诉的，不予受理。" }] := by exact ⟨rfl, rfl, rfl, rfl⟩

-- The combined public entry keeps its article 9 source and article 11 support.
theorem combined_source_binding :
    combined.reading.source = evidenceRule.reading.source ∧
    combined.reading.supporting.map (fun x => x.source) = [refilingRule.reading.source] := by
  exact ⟨rfl, rfl⟩

example : refilingRule.expected ⟨.established, .established, .established, .established, .undetermined⟩ =
    (.established, .undetermined) := by decide

end CnLaw.Semantics.Family.ProtectionOrderDivorce
