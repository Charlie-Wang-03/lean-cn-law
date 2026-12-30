import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2023〕13号第46条，2023-12-05施行；时间适用另核。 -/
namespace CnLaw.Semantics.Contracts.RevocationRestitution
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  suit : FactStatus
  consequenceRequest : FactStatus
  lawfulSupport : FactStatus
  hearingRequest : FactStatus
  jurisdiction : FactStatus
  creditorJudgment : FactStatus
  revocationJudgment : FactStatus
  executionRequest : FactStatus
  debtorRight : FactStatus
  preservationRequest : FactStatus
  lawfulPreservation : FactStatus
  reverseClaim : FactStatus
  eligible : FactStatus
  notice : FactStatus
  offsetEstablished : FactStatus
  opposable : FactStatus

@[legal_model] def restitution : LegalModel (Facts → FactStatus) :=
 ⟨{ source := { provision := ⟨.registered "civil_code_contract_general_interp", "2023-05-23", .ordinary 46, "1"⟩
                quotation := "债权人在撤销权诉讼中同时请求债务人的相对人向债务人承担返还财产、折价补偿、履行到期债务等法律后果的，人民法院依法予以支持。" }
    methods := [.literal]
    conclusion := "依法支持相对人向债务人承担所请求的法律后果。"
    scopeNote := "具体后果和依法支持条件外部认定，不直接产生向债权人的付款义务。"
    externalFacts := ["诉讼、同时请求及依法支持条件。"] },
  fun f => f.suit.and (f.consequenceRequest.and f.lawfulSupport)⟩

@[legal_model] def hearing : LegalModel (Facts → FactStatus × FactStatus) :=
 ⟨{ source := { provision := ⟨.registered "civil_code_contract_general_interp", "2023-05-23", .ordinary 46, "2"⟩
                quotation := "债权人请求受理撤销权诉讼的人民法院一并审理其与债务人之间的债权债务关系，属于该人民法院管辖的，可以合并审理。不属于该人民法院管辖的，应当告知其向有管辖权的人民法院另行起诉。" }
    methods := [.literal]
    conclusion := "有管辖可合并审理；无管辖应告知另诉。"
    scopeNote := "可以不等于必须；否定仅排除对应路径。"
    externalFacts := ["请求及管辖。"] },
  fun f => (f.suit.and (f.hearingRequest.and f.jurisdiction), f.suit.and (f.hearingRequest.and f.jurisdiction.not))⟩

@[legal_model] def execution : LegalModel (Facts → FactStatus × FactStatus) :=
 ⟨{ source := { provision := ⟨.registered "civil_code_contract_general_interp", "2023-05-23", .ordinary 46, "3"⟩
                quotation := "债权人依据其与债务人的诉讼、撤销权诉讼产生的生效法律文书申请强制执行的，人民法院可以就债务人对相对人享有的权利采取强制执行措施以实现债权人的债权。债权人在撤销权诉讼中，申请对相对人的财产采取保全措施的，人民法院依法予以准许。" }
    methods := [.literal]
    conclusion := "可以就债务人对相对人的权利采取执行措施；依法准许保全。"
    scopeNote := "不保证实际执行或受偿；此候选口径要求两类文书；另一口径与事实须另行复核。"
    externalFacts := ["两类生效文书、申请、权利及依法保全条件。"] },
  fun f => (f.creditorJudgment.and (f.revocationJudgment.and (f.executionRequest.and f.debtorRight)),
            f.suit.and (f.preservationRequest.and f.lawfulPreservation))⟩

/-- 仅汇总外部判断，不推导抵销对执行的效力。 -/
@[legal_auxiliary "汇总外部判断，不作为独立法律规则"] def offsetEffect (f : Facts) : FactStatus :=
 f.debtorRight.and (f.reverseClaim.and (f.eligible.and (f.notice.and (f.offsetEstablished.and f.opposable))))

/-- 另一文书口径仅供法律复核，不预断其成立。 -/
@[legal_auxiliary "供审查的另一文书口径"] def eitherDocumentExecution (f : Facts) : FactStatus :=
 (f.creditorJudgment.or f.revocationJudgment).and (f.executionRequest.and f.debtorRight)

@[legal_model] def combined : LegalModel (Facts → FactStatus × (FactStatus × FactStatus) × (FactStatus × FactStatus) × FactStatus) :=
 ⟨{ source := restitution.reading.source
    methods := [.literal, .systematic]
    conclusion := "并列返还、审理、执行保全和抵销外部判断的汇总。"
    scopeNote := "不等同实际受偿；抵销效果另行认定。"
    supporting := [⟨hearing.reading.source, .relatedProvision, "第46条第2款"⟩, ⟨execution.reading.source, .relatedProvision, "第46条第3款"⟩]
    externalFacts := ["分别核实事实与法律判断。"] },
  fun f => (restitution.expected f, hearing.expected f, execution.expected f, offsetEffect f)⟩

theorem combined_spec (f : Facts) :
 (combined.expected f).1 = f.suit.and (f.consequenceRequest.and f.lawfulSupport) ∧
 (combined.expected f).2.1.1 = f.suit.and (f.hearingRequest.and f.jurisdiction) ∧
 (combined.expected f).2.1.2 = f.suit.and (f.hearingRequest.and f.jurisdiction.not) ∧
 (combined.expected f).2.2.1.1 = f.creditorJudgment.and (f.revocationJudgment.and (f.executionRequest.and f.debtorRight)) ∧
 (combined.expected f).2.2.1.2 = f.suit.and (f.preservationRequest.and f.lawfulPreservation) ∧
 (combined.expected f).2.2.2 = f.debtorRight.and (f.reverseClaim.and (f.eligible.and (f.notice.and (f.offsetEstablished.and f.opposable)))) := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem source_exact :
 restitution.reading.source.provision.law = .registered "civil_code_contract_general_interp" ∧
 restitution.reading.source.provision.article = .ordinary 46 ∧ restitution.reading.source.provision.paragraph = "1" ∧
 hearing.reading.source.provision.article = .ordinary 46 ∧ hearing.reading.source.provision.paragraph = "2" ∧
 execution.reading.source.provision.article = .ordinary 46 ∧ execution.reading.source.provision.paragraph = "3" := by decide

example : hearing.expected ⟨.established, .established, .established, .established, .undetermined,
 .established, .established, .established, .established, .established, .established,
 .established, .established, .established, .established, .undetermined⟩ = (.undetermined, .undetermined) := by decide
example : offsetEffect ⟨.established, .established, .established, .established, .established,
 .established, .established, .established, .established, .established, .established,
 .established, .established, .established, .established, .undetermined⟩ = .undetermined := by decide
theorem source_full_1 :
 restitution.reading.source.provision.law = .registered "civil_code_contract_general_interp" ∧
 restitution.reading.source.provision.edition = "2023-05-23" ∧
 restitution.reading.source.provision.article = .ordinary 46 ∧
 restitution.reading.source.provision.paragraph = "1" ∧
 restitution.reading.source.quotation = "债权人在撤销权诉讼中同时请求债务人的相对人向债务人承担返还财产、折价补偿、履行到期债务等法律后果的，人民法院依法予以支持。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem source_full_2 :
 hearing.reading.source.provision.law = .registered "civil_code_contract_general_interp" ∧
 hearing.reading.source.provision.edition = "2023-05-23" ∧
 hearing.reading.source.provision.article = .ordinary 46 ∧
 hearing.reading.source.provision.paragraph = "2" ∧
 hearing.reading.source.quotation = "债权人请求受理撤销权诉讼的人民法院一并审理其与债务人之间的债权债务关系，属于该人民法院管辖的，可以合并审理。不属于该人民法院管辖的，应当告知其向有管辖权的人民法院另行起诉。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem source_full_3 :
 execution.reading.source.provision.law = .registered "civil_code_contract_general_interp" ∧
 execution.reading.source.provision.edition = "2023-05-23" ∧
 execution.reading.source.provision.article = .ordinary 46 ∧
 execution.reading.source.provision.paragraph = "3" ∧
 execution.reading.source.quotation = "债权人依据其与债务人的诉讼、撤销权诉讼产生的生效法律文书申请强制执行的，人民法院可以就债务人对相对人享有的权利采取强制执行措施以实现债权人的债权。债权人在撤销权诉讼中，申请对相对人的财产采取保全措施的，人民法院依法予以准许。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩


theorem supporting_order_exact :
 combined.reading.source = restitution.reading.source ∧
 combined.reading.supporting = [⟨hearing.reading.source, .relatedProvision, "第46条第2款"⟩,
   ⟨execution.reading.source, .relatedProvision, "第46条第3款"⟩] := by
 exact ⟨rfl, rfl⟩

@[legal_auxiliary "独立规格真值表"] def specAnd (a b : FactStatus) : FactStatus :=
 match a, b with
 | .negated, _ => .negated
 | _, .negated => .negated
 | .established, .established => .established
 | _, _ => .undetermined

/-- 独立的三值析取规格：任何一项成立即成立，两项均否定才否定。 -/
@[legal_auxiliary "独立三值析取规格真值表"] def specOr (a b : FactStatus) : FactStatus :=
 match a, b with
 | .established, _ => .established
 | _, .established => .established
 | .negated, .negated => .negated
 | _, _ => .undetermined

@[legal_auxiliary "独立规格真值表"] def specNot : FactStatus → FactStatus
 | .established => .negated
 | .negated => .established
 | .undetermined => .undetermined

@[legal_auxiliary "三值合取与独立真值表的通用等价"] theorem and_matches_spec (a b : FactStatus) : a.and b = specAnd a b := by
 cases a <;> cases b <;> rfl

@[legal_auxiliary "三值否定与独立真值表的通用等价"] theorem not_matches_spec (a : FactStatus) : a.not = specNot a := by
 cases a <;> rfl

theorem independent_spec (f : Facts) :
 (combined.expected f).1 = specAnd f.suit (specAnd f.consequenceRequest f.lawfulSupport) ∧
 (combined.expected f).2.1.1 = specAnd f.suit (specAnd f.hearingRequest f.jurisdiction) ∧
 (combined.expected f).2.1.2 = specAnd f.suit (specAnd f.hearingRequest (specNot f.jurisdiction)) ∧
 (combined.expected f).2.2.1.1 = specAnd f.creditorJudgment (specAnd f.revocationJudgment (specAnd f.executionRequest f.debtorRight)) ∧
 (combined.expected f).2.2.1.2 = specAnd f.suit (specAnd f.preservationRequest f.lawfulPreservation) ∧
 (combined.expected f).2.2.2 = specAnd f.debtorRight (specAnd f.reverseClaim (specAnd f.eligible (specAnd f.notice (specAnd f.offsetEstablished f.opposable)))) := by
 simp only [combined, restitution, hearing, execution, offsetEffect, and_matches_spec, not_matches_spec, and_self]

/-- 全输入域刻画备选文书口径；此为模型承诺，并非法学定论。 -/
@[legal_auxiliary "待复核的备选文书路径与独立三值规格的等价"] theorem either_document_independent_spec (f : Facts) :
 eitherDocumentExecution f = specAnd (specOr f.creditorJudgment f.revocationJudgment)
   (specAnd f.executionRequest f.debtorRight) := by
 cases h₁ : f.creditorJudgment <;> cases h₂ : f.revocationJudgment <;>
 cases h₃ : f.executionRequest <;> cases h₄ : f.debtorRight <;>
 simp [eitherDocumentExecution, specOr, specAnd, h₁, h₂, h₃, h₄, FactStatus.or, FactStatus.and]

/-- 备选路径确有待核输入，不把未知文书视为不存在。 -/
@[legal_auxiliary "备选文书路径待核状态的可达见证"] theorem either_document_pending_witness : ∃ f : Facts,
 f.creditorJudgment = .undetermined ∧ f.revocationJudgment = .negated ∧
 f.executionRequest = .established ∧ f.debtorRight = .established ∧
 eitherDocumentExecution f = .undetermined := by
 refine ⟨⟨.established, .established, .established, .established, .established,
 .undetermined, .negated, .established, .established, .established, .established,
 .established, .established, .established, .established, .established⟩, ?_⟩
 decide

example : ∃ f : Facts, (execution.expected f).1 = .undetermined ∧ eitherDocumentExecution f = .established := by
 refine ⟨⟨.established, .established, .established, .established, .established,
 .established, .undetermined, .established, .established, .established, .established,
 .established, .established, .established, .established, .established⟩, ?_⟩
 decide

end CnLaw.Semantics.Contracts.RevocationRestitution
