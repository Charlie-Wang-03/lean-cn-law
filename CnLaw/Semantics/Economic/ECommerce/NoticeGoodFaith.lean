import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2020〕9号，2020-08-24通过，2020-09-14施行；正文第二、五点。 -/
namespace CnLaw.Semantics.Economic.ECommerce.NoticeGoodFaith
open CnLaw CnLaw.Organization

@[legal_model] structure NoticeFacts where
  lawfulNoticeReceived : FactStatus
  timelyForwarded : FactStatus
  necessaryMeasuresTaken : FactStatus
  enlargedHarmClaim : FactStatus
  objectiveMismatch : FactStatus
  litigationGoodFaithClaim : FactStatus
  exemptionRequested : FactStatus
  proofProduced : FactStatus
  courtVerified : FactStatus

@[legal_model] def forwardingAndMeasures : LegalModel
    (NoticeFacts → (FactStatus × FactStatus) × (FactStatus × FactStatus)) :=
  ⟨{ source := { provision := ⟨.pending "spc_network_ip_reply_2020_9" "最高人民法院关于涉网络知识产权侵权纠纷几个法律适用问题的批复", "2020-08-24", .ordinary 2, "1"⟩
                 quotation := "网络服务提供者、电子商务平台经营者收到知识产权权利人依法发出的通知后，应当及时将权利人的通知转送相关网络用户、平台内经营者，并根据构成侵权的初步证据和服务类型采取必要措施；未依法采取必要措施，权利人主张网络服务提供者、电子商务平台经营者对损害的扩大部分与网络用户、平台内经营者承担连带责任的，人民法院可以依法予以支持。" }
     methods := [.literal]
     conclusion := "分别表示及时转送义务、及时转送履行、必要措施义务及扩大损害连带责任请求进入依法裁量。"
     scopeNote := "正文分点以 ordinary 编码，并非全国法条号；措施是否必要依法结合初步证据及服务类型判断，损害与因果须另核，裁量入口不等于判决支持。"
     externalFacts := ["同一依法通知的收到、及时转送、依法采取必要措施及权利人扩大损害连带责任主张。"] },
   fun f => ((f.lawfulNoticeReceived, f.lawfulNoticeReceived.and f.timelyForwarded),
     (f.lawfulNoticeReceived, f.lawfulNoticeReceived.and
       (f.necessaryMeasuresTaken.not.and f.enlargedHarmClaim)))⟩

@[legal_model] def goodFaithExemption : LegalModel (NoticeFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc_network_ip_reply_2020_9" "最高人民法院关于涉网络知识产权侵权纠纷几个法律适用问题的批复", "2020-08-24", .ordinary 5, "1"⟩
                 quotation := "知识产权权利人发出的通知内容与客观事实不符，但其在诉讼中主张该通知系善意提交并请求免责，且能够举证证明的，人民法院依法审查属实后应当予以支持。" }
     methods := [.literal]
     conclusion := "符合本点条件时法院应支持该权利人就该通知提出的免责请求。"
     scopeNote := "仅为本规则入口，不排除其他依据；未证明善意不等于证明恶意，不决定其他责任。"
     externalFacts := ["同一通知客观不符、诉中主张善意、请求免责、举证证明及法院依法审查属实分别核实。"] },
   fun f => f.objectiveMismatch.and (f.litigationGoodFaithClaim.and
      (f.exemptionRequested.and (f.proofProduced.and f.courtVerified)))⟩

@[legal_model] def combined : LegalModel
    (NoticeFacts → ((FactStatus × FactStatus) × (FactStatus × FactStatus)) × FactStatus) :=
  ⟨{ source := forwardingAndMeasures.reading.source
     methods := [.literal]
     conclusion := "组合第二点的义务、履行及裁量入口与第五点的权利人免责请求。"
     scopeNote := "所有输入指向同一通知；不以一项推定另一项，亦不推定裁量结果。"
     supporting := [{ source := goodFaithExemption.reading.source, role := .relatedProvision
                      scopeNote := "第五点是权利人善意错误通知免责请求的直接法源。" }]
     externalFacts := ["各项事实由外部独立查明。"] },
   fun f => (forwardingAndMeasures.expected f, goodFaithExemption.expected f)⟩

theorem combined_established (f : NoticeFacts) :
    ((combined.expected f).1.1.1 = .established ↔ f.lawfulNoticeReceived = .established) ∧
    ((combined.expected f).1.1.2 = .established ↔ f.lawfulNoticeReceived = .established ∧ f.timelyForwarded = .established) ∧
    ((combined.expected f).1.2.1 = .established ↔ f.lawfulNoticeReceived = .established) ∧
    ((combined.expected f).1.2.2 = .established ↔ f.lawfulNoticeReceived = .established ∧ f.necessaryMeasuresTaken = .negated ∧ f.enlargedHarmClaim = .established) ∧
    ((combined.expected f).2 = .established ↔ f.objectiveMismatch = .established ∧ f.litigationGoodFaithClaim = .established ∧ f.exemptionRequested = .established ∧ f.proofProduced = .established ∧ f.courtVerified = .established) := by
  simp only [combined, forwardingAndMeasures, goodFaithExemption, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, iff_self, true_and]

theorem combined_negated (f : NoticeFacts) :
    ((combined.expected f).1.1.1 = .negated ↔ f.lawfulNoticeReceived = .negated) ∧
    ((combined.expected f).1.1.2 = .negated ↔ f.lawfulNoticeReceived = .negated ∨ f.timelyForwarded = .negated) ∧
    ((combined.expected f).1.2.1 = .negated ↔ f.lawfulNoticeReceived = .negated) ∧
    ((combined.expected f).1.2.2 = .negated ↔ f.lawfulNoticeReceived = .negated ∨ f.necessaryMeasuresTaken = .established ∨ f.enlargedHarmClaim = .negated) ∧
    ((combined.expected f).2 = .negated ↔ f.objectiveMismatch = .negated ∨ f.litigationGoodFaithClaim = .negated ∨ f.exemptionRequested = .negated ∨ f.proofProduced = .negated ∨ f.courtVerified = .negated) := by
  simp only [combined, forwardingAndMeasures, goodFaithExemption, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, iff_self, true_and]

theorem combined_undetermined (f : NoticeFacts) :
    ((combined.expected f).1.1.1 = .undetermined ↔ (combined.expected f).1.1.1 ≠ .established ∧ (combined.expected f).1.1.1 ≠ .negated) ∧
    ((combined.expected f).1.1.2 = .undetermined ↔ (combined.expected f).1.1.2 ≠ .established ∧ (combined.expected f).1.1.2 ≠ .negated) ∧
    ((combined.expected f).1.2.1 = .undetermined ↔ (combined.expected f).1.2.1 ≠ .established ∧ (combined.expected f).1.2.1 ≠ .negated) ∧
    ((combined.expected f).1.2.2 = .undetermined ↔ (combined.expected f).1.2.2 ≠ .established ∧ (combined.expected f).1.2.2 ≠ .negated) ∧
    ((combined.expected f).2 = .undetermined ↔ (combined.expected f).2 ≠ .established ∧ (combined.expected f).2 ≠ .negated) := by
  have status (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨status _, status _, status _, status _, status _⟩

theorem forwarding_independent (f : NoticeFacts) (s : FactStatus) :
    (combined.expected { f with timelyForwarded := s }).1.2 = (combined.expected f).1.2 ∧
    (combined.expected { f with timelyForwarded := s }).2 = (combined.expected f).2 := by constructor <;> rfl

theorem source_locations :
    forwardingAndMeasures.reading.source.provision.law = .pending "spc_network_ip_reply_2020_9" "最高人民法院关于涉网络知识产权侵权纠纷几个法律适用问题的批复" ∧
    forwardingAndMeasures.reading.source.provision.edition = "2020-08-24" ∧
    forwardingAndMeasures.reading.source.provision.article = .ordinary 2 ∧
    forwardingAndMeasures.reading.source.provision.paragraph = "1" ∧
    goodFaithExemption.reading.source.provision.law = forwardingAndMeasures.reading.source.provision.law ∧
    goodFaithExemption.reading.source.provision.edition = "2020-08-24" ∧
    goodFaithExemption.reading.source.provision.article = .ordinary 5 ∧
    goodFaithExemption.reading.source.provision.paragraph = "1" := by decide

theorem source_mismatch :
    forwardingAndMeasures.reading.source.provision.article ≠ .ordinary 1 ∧
    forwardingAndMeasures.reading.source.provision.article ≠ .ordinary 3 ∧
    goodFaithExemption.reading.source.provision.article ≠ .ordinary 4 ∧
    goodFaithExemption.reading.source.provision.article ≠ .ordinary 6 ∧
    forwardingAndMeasures.reading.source.provision.law ≠ .registered "cn_05_052" ∧
    goodFaithExemption.reading.source.provision.law ≠ .registered "cn_05_052" ∧
    forwardingAndMeasures.reading.source.provision.edition ≠ "2020-09-14" ∧
    goodFaithExemption.reading.source.provision.paragraph ≠ "2" := by decide

theorem exact_source_texts :
    forwardingAndMeasures.reading.source.quotation = "网络服务提供者、电子商务平台经营者收到知识产权权利人依法发出的通知后，应当及时将权利人的通知转送相关网络用户、平台内经营者，并根据构成侵权的初步证据和服务类型采取必要措施；未依法采取必要措施，权利人主张网络服务提供者、电子商务平台经营者对损害的扩大部分与网络用户、平台内经营者承担连带责任的，人民法院可以依法予以支持。" ∧
    goodFaithExemption.reading.source.quotation = "知识产权权利人发出的通知内容与客观事实不符，但其在诉讼中主张该通知系善意提交并请求免责，且能够举证证明的，人民法院依法审查属实后应当予以支持。" := by constructor <;> rfl

theorem examples :
    combined.expected ⟨.established, .negated, .established, .established, .established, .established, .established, .established, .undetermined⟩ =
      (((.established, .negated), (.established, .negated)), .undetermined) ∧
    combined.expected ⟨.established, .established, .negated, .established, .established, .established, .established, .established, .established⟩ =
      (((.established, .established), (.established, .established)), .established) ∧
    goodFaithExemption.expected ⟨.established, .established, .established, .established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    forwardingAndMeasures.expected ⟨.established, .undetermined, .established, .established, .established, .established, .established, .established, .established⟩ =
      ((.established, .undetermined), (.established, .negated)) := by decide

end CnLaw.Semantics.Economic.ECommerce.NoticeGoodFaith
