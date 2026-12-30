import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 第二次修正的司法解释，2026-08-15施行。待登记法源不是全国法覆盖。 -/
namespace CnLaw.Semantics.Ecology.EcologyCodeBook1.PublicInterestStanding
open CnLaw CnLaw.Organization

@[legal_model] structure Event where
  withinFiveYears : FactStatus
  organization : FactStatus
  business : FactStatus
  legalOrRegulatoryViolation : FactStatus
  violationInBusiness : FactStatus
  administrativeOrCriminalPenalty : FactStatus
  penaltyForViolation : FactStatus

@[legal_model] def eventMatch (e : Event) : FactStatus :=
  e.withinFiveYears.and (e.organization.and (e.business.and
    (e.legalOrRegulatoryViolation.and (e.violationInBusiness.and
      (e.administrativeOrCriminalPenalty.and e.penaltyForViolation)))))

@[legal_model] structure Facts where
  listedOrganization : FactStatus
  legallyRegistered : FactStatus
  listedAuthority : FactStatus
  charterPublicPurpose : FactStatus
  mainBusinessPublicPurpose : FactStatus
  actualEcologyActivity : FactStatus
  caseInterestRelatedToPurpose : FactStatus
  caseInterestRelatedToBusiness : FactStatus
  events : List Event
  searchComplete : FactStatus
  registrationCertificate : FactStatus
  charter : FactStatus
  annualReports : FactStatus
  inspectionReports : FactStatus
  declaration : FactStatus
  signedByLeader : FactStatus
  sealed : FactStatus

@[legal_model] def rules : LegalModel (Facts → FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc-eco-civil-public-interest-2015" "最高人民法院关于审理生态环境民事公益诉讼案件适用法律若干问题的解释", "2026-08-15", .ordinary 2, "1"⟩
                 quotation := "依照法律、法规的规定，在设区的市级以上人民政府民政部门登记的社会团体、基金会以及社会服务机构等，可以认定为生态环境法典第一百四十七条规定的社会组织。" }
     methods := [.literal]
     conclusion := "分别判断明列组织登记、公益活动、案件关联、五年记录和提交材料。"
     scopeNote := "肯定路径并非最终资格或裁判；名单外、未查明和跨时问题应另核。五年时间范围由外部依法确定。"
     supporting := [
       { source := { provision := ⟨.pending "spc-eco-civil-public-interest-2015" "最高人民法院关于审理生态环境民事公益诉讼案件适用法律若干问题的解释", "2026-08-15", .ordinary 8, "1"⟩
                     quotation := "提起生态环境民事公益诉讼应当提交下列材料：" }
         role := .relatedProvision, scopeNote := "第八条材料清单总则。" },
       { source := { provision := ⟨.pending "spc-eco-civil-public-interest-2015" "最高人民法院关于审理生态环境民事公益诉讼案件适用法律若干问题的解释", "2026-08-15", .ordinary 3, "1"⟩
                     quotation := "设区的市，自治州、盟、地区，不设区的地级市，直辖市的区以上人民政府民政部门，可以认定为生态环境法典第一百四十七条规定的“设区的市级以上人民政府民政部门”。" }
         role := .relatedProvision, scopeNote := "本条款独立作为对应输出的直接依据。" },
       { source := { provision := ⟨.pending "spc-eco-civil-public-interest-2015" "最高人民法院关于审理生态环境民事公益诉讼案件适用法律若干问题的解释", "2026-08-15", .ordinary 4, "1"⟩
                     quotation := "社会组织章程确定的宗旨和主要业务范围是维护社会公共利益，且从事生态环境保护公益活动的，可以认定为生态环境法典第一百四十七条规定的“专门从事生态环境保护公益活动”。" }
         role := .relatedProvision, scopeNote := "本条款独立作为对应输出的直接依据。" },
       { source := { provision := ⟨.pending "spc-eco-civil-public-interest-2015" "最高人民法院关于审理生态环境民事公益诉讼案件适用法律若干问题的解释", "2026-08-15", .ordinary 4, "2"⟩
                     quotation := "社会组织提起的诉讼所涉及的社会公共利益，应与其宗旨和业务范围具有关联性。" }
         role := .relatedProvision, scopeNote := "本条款独立作为对应输出的直接依据。" },
       { source := { provision := ⟨.pending "spc-eco-civil-public-interest-2015" "最高人民法院关于审理生态环境民事公益诉讼案件适用法律若干问题的解释", "2026-08-15", .ordinary 5, "1"⟩
                     quotation := "社会组织在提起诉讼前五年内未因从事业务活动违反法律、法规的规定受过行政、刑事处罚的，可以认定为生态环境法典第一百四十七条规定的“无违法记录”。" }
         role := .relatedProvision, scopeNote := "本条款独立作为对应输出的直接依据。" },
       { source := { provision := ⟨.pending "spc-eco-civil-public-interest-2015" "最高人民法院关于审理生态环境民事公益诉讼案件适用法律若干问题的解释", "2026-08-15", .ordinary 8, "1.3"⟩
                     quotation := "社会组织提起诉讼的，应当提交社会组织登记证书、章程、起诉前连续五年的年度工作报告书或者年检报告书，以及由其法定代表人或者负责人签字并加盖公章的无违法记录的声明。" }
         role := .relatedProvision, scopeNote := "本条款独立作为对应输出的直接依据。" }
     ]
     externalFacts := ["机关、组织、记录、时间范围和材料状态由证据核定；记录搜索是否完整亦须核定。"] },
   fun f =>
     (f.listedOrganization.and (f.legallyRegistered.and f.listedAuthority),
      f.charterPublicPurpose.and (f.mainBusinessPublicPurpose.and f.actualEcologyActivity),
      f.caseInterestRelatedToPurpose.and f.caseInterestRelatedToBusiness,
      (FactStatus.any (f.events.map eventMatch)).not.and (match f.searchComplete with | .established => .established | _ => .undetermined),
      f.registrationCertificate.and (f.charter.and ((f.annualReports.or f.inspectionReports).and
        (f.declaration.and (f.signedByLeader.and f.sealed)))))⟩

/-- 全称固定所有公开输出的顺序及其输入。 -/
theorem outputs (f : Facts) :
    (rules.expected f).1 = f.listedOrganization.and (f.legallyRegistered.and f.listedAuthority) ∧
    (rules.expected f).2.1 = f.charterPublicPurpose.and (f.mainBusinessPublicPurpose.and f.actualEcologyActivity) ∧
    (rules.expected f).2.2.1 = f.caseInterestRelatedToPurpose.and f.caseInterestRelatedToBusiness ∧
    (rules.expected f).2.2.2.1 = (FactStatus.any (f.events.map eventMatch)).not.and (match f.searchComplete with | .established => .established | _ => .undetermined) ∧
    (rules.expected f).2.2.2.2 = f.registrationCertificate.and (f.charter.and ((f.annualReports.or f.inspectionReports).and
      (f.declaration.and (f.signedByLeader.and f.sealed)))) := by simp [rules]

theorem components_established (f : Facts) :
    ((rules.expected f).1 = .established ↔ f.listedOrganization = .established ∧
      f.legallyRegistered = .established ∧ f.listedAuthority = .established) ∧
    ((rules.expected f).2.1 = .established ↔ f.charterPublicPurpose = .established ∧
      f.mainBusinessPublicPurpose = .established ∧ f.actualEcologyActivity = .established) ∧
    ((rules.expected f).2.2.1 = .established ↔ f.caseInterestRelatedToPurpose = .established ∧
      f.caseInterestRelatedToBusiness = .established) ∧
    ((rules.expected f).2.2.2.2 = .established ↔ f.registrationCertificate = .established ∧
      f.charter = .established ∧ (f.annualReports = .established ∨ f.inspectionReports = .established) ∧
      f.declaration = .established ∧ f.signedByLeader = .established ∧ f.sealed = .established) := by
  simp only [rules, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    iff_self, true_and]

theorem event_qualifies (e : Event) : eventMatch e = .established ↔
    e.withinFiveYears = .established ∧ e.organization = .established ∧
    e.business = .established ∧ e.legalOrRegulatoryViolation = .established ∧
    e.violationInBusiness = .established ∧ e.administrativeOrCriminalPenalty = .established ∧
    e.penaltyForViolation = .established := by
  simp only [eventMatch, FactStatus.and_eq_established_iff]

theorem event_not_qualifies (e : Event) : eventMatch e = .negated ↔
    e.withinFiveYears = .negated ∨ e.organization = .negated ∨
    e.business = .negated ∨ e.legalOrRegulatoryViolation = .negated ∨
    e.violationInBusiness = .negated ∨ e.administrativeOrCriminalPenalty = .negated ∨
    e.penaltyForViolation = .negated := by
  simp only [eventMatch, FactStatus.and_eq_negated_iff]

theorem no_events_but_search_incomplete (f : Facts) (h : f.events = [])
    (hc : f.searchComplete ≠ .established) : (rules.expected f).2.2.2.1 = .undetermined := by
  cases hs : f.searchComplete <;> simp_all [rules, FactStatus.any, FactStatus.not, FactStatus.and]

theorem known_penalty (f : Facts) (e : Event) (h : e ∈ f.events)
    (he : eventMatch e = .established) : (rules.expected f).2.2.2.1 = .negated := by
  have ha : FactStatus.any (f.events.map eventMatch) = .established := by
    apply (FactStatus.any_eq_established_iff _).mpr
    exact ⟨eventMatch e, List.mem_map.mpr ⟨e, h, rfl⟩, he⟩
  simp [rules, ha, FactStatus.not, FactStatus.negated_and]

theorem clean_iff (f : Facts) :
    (rules.expected f).2.2.2.1 = .established ↔
      f.searchComplete = .established ∧ ∀ e ∈ f.events, eventMatch e = .negated := by
  cases h : f.searchComplete <;>
    simp [rules, h, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
      FactStatus.any_eq_negated_iff]

theorem record_undetermined (f : Facts) :
    (rules.expected f).2.2.2.1 = .undetermined ↔
      (rules.expected f).2.2.2.1 ≠ .established ∧
      (rules.expected f).2.2.2.1 ≠ .negated := by
  cases h : (rules.expected f).2.2.2.1 <;> decide

theorem outside_business (e : Event) (h : e.business = .negated) :
    eventMatch e = .negated := by
  exact event_not_qualifies e |>.mpr (Or.inr (Or.inr (Or.inl h)))

theorem unresolved_business (e : Event)
    (h₁ : e.withinFiveYears = .established) (h₂ : e.organization = .established)
    (h₃ : e.business = .undetermined) (h₄ : e.legalOrRegulatoryViolation = .established)
    (h₅ : e.administrativeOrCriminalPenalty = .established)
    (h₆ : e.penaltyForViolation = .established)
    (h₇ : e.violationInBusiness = .established) :
    eventMatch e = .undetermined := by
  simp [eventMatch, h₁, h₂, h₃, h₄, h₅, h₆, h₇, FactStatus.and]

theorem clean_negated_iff (f : Facts) :
    (rules.expected f).2.2.2.1 = .negated ↔
      ∃ e ∈ f.events, eventMatch e = .established := by
  cases h : f.searchComplete <;>
    simp [rules, h, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
      FactStatus.any_eq_established_iff]

theorem components_negated (f : Facts) :
    ((rules.expected f).1 = .negated ↔ f.listedOrganization = .negated ∨
      f.legallyRegistered = .negated ∨ f.listedAuthority = .negated) ∧
    ((rules.expected f).2.1 = .negated ↔ f.charterPublicPurpose = .negated ∨
      f.mainBusinessPublicPurpose = .negated ∨ f.actualEcologyActivity = .negated) ∧
    ((rules.expected f).2.2.1 = .negated ↔ f.caseInterestRelatedToPurpose = .negated ∨
      f.caseInterestRelatedToBusiness = .negated) ∧
    ((rules.expected f).2.2.2.2 = .negated ↔ f.registrationCertificate = .negated ∨
      f.charter = .negated ∨ (f.annualReports = .negated ∧ f.inspectionReports = .negated) ∨
      f.declaration = .negated ∨ f.signedByLeader = .negated ∨ f.sealed = .negated) := by
  simp only [rules, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    iff_self, true_and]

theorem sources_exact :
    rules.reading.source = ⟨⟨.pending "spc-eco-civil-public-interest-2015" "最高人民法院关于审理生态环境民事公益诉讼案件适用法律若干问题的解释", "2026-08-15", .ordinary 2, "1"⟩, "依照法律、法规的规定，在设区的市级以上人民政府民政部门登记的社会团体、基金会以及社会服务机构等，可以认定为生态环境法典第一百四十七条规定的社会组织。"⟩ ∧
    rules.supporting = [
      ⟨⟨.pending "spc-eco-civil-public-interest-2015" "最高人民法院关于审理生态环境民事公益诉讼案件适用法律若干问题的解释", "2026-08-15", .ordinary 8, "1"⟩, "提起生态环境民事公益诉讼应当提交下列材料："⟩,
      ⟨⟨.pending "spc-eco-civil-public-interest-2015" "最高人民法院关于审理生态环境民事公益诉讼案件适用法律若干问题的解释", "2026-08-15", .ordinary 3, "1"⟩, "设区的市，自治州、盟、地区，不设区的地级市，直辖市的区以上人民政府民政部门，可以认定为生态环境法典第一百四十七条规定的“设区的市级以上人民政府民政部门”。"⟩,
      ⟨⟨.pending "spc-eco-civil-public-interest-2015" "最高人民法院关于审理生态环境民事公益诉讼案件适用法律若干问题的解释", "2026-08-15", .ordinary 4, "1"⟩, "社会组织章程确定的宗旨和主要业务范围是维护社会公共利益，且从事生态环境保护公益活动的，可以认定为生态环境法典第一百四十七条规定的“专门从事生态环境保护公益活动”。"⟩,
      ⟨⟨.pending "spc-eco-civil-public-interest-2015" "最高人民法院关于审理生态环境民事公益诉讼案件适用法律若干问题的解释", "2026-08-15", .ordinary 4, "2"⟩, "社会组织提起的诉讼所涉及的社会公共利益，应与其宗旨和业务范围具有关联性。"⟩,
      ⟨⟨.pending "spc-eco-civil-public-interest-2015" "最高人民法院关于审理生态环境民事公益诉讼案件适用法律若干问题的解释", "2026-08-15", .ordinary 5, "1"⟩, "社会组织在提起诉讼前五年内未因从事业务活动违反法律、法规的规定受过行政、刑事处罚的，可以认定为生态环境法典第一百四十七条规定的“无违法记录”。"⟩,
      ⟨⟨.pending "spc-eco-civil-public-interest-2015" "最高人民法院关于审理生态环境民事公益诉讼案件适用法律若干问题的解释", "2026-08-15", .ordinary 8, "1.3"⟩, "社会组织提起诉讼的，应当提交社会组织登记证书、章程、起诉前连续五年的年度工作报告书或者年检报告书，以及由其法定代表人或者负责人签字并加盖公章的无违法记录的声明。"⟩
    ] := by constructor <;> rfl

/-- Each output has exactly three states; this also covers the unresolved branch. -/
theorem output_pending (f : Facts) :
    ((rules.expected f).1 = .undetermined ↔ (rules.expected f).1 ≠ .established ∧ (rules.expected f).1 ≠ .negated) ∧
    ((rules.expected f).2.1 = .undetermined ↔ (rules.expected f).2.1 ≠ .established ∧ (rules.expected f).2.1 ≠ .negated) ∧
    ((rules.expected f).2.2.1 = .undetermined ↔ (rules.expected f).2.2.1 ≠ .established ∧ (rules.expected f).2.2.1 ≠ .negated) ∧
    ((rules.expected f).2.2.2.1 = .undetermined ↔ (rules.expected f).2.2.2.1 ≠ .established ∧ (rules.expected f).2.2.2.1 ≠ .negated) ∧
    ((rules.expected f).2.2.2.2 = .undetermined ↔ (rules.expected f).2.2.2.2 ≠ .established ∧ (rules.expected f).2.2.2.2 ≠ .negated) := by
  have status (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨status _, status _, status _, status _, status _⟩

example : eventMatch ⟨.established, .established, .established, .established,
    .established, .established, .established⟩ = .established := by decide

example : eventMatch ⟨.established, .established, .negated, .established,
    .established, .established, .established⟩ = .negated := by decide

example : eventMatch ⟨.established, .established, .undetermined, .established,
    .established, .established, .established⟩ = .undetermined := by decide

end CnLaw.Semantics.Ecology.EcologyCodeBook1.PublicInterestStanding
